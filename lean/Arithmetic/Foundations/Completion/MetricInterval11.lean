import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Recovering dimensions and intersections from unbased subspace distances.
The endpoints need not be complementary and the ambient dimension is arbitrary. -/
namespace MetricInterval
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
variable {U W X Y : Submodule K V}

def dim (X : Submodule K V) : ℤ := finrank K X

def dist (X Y : Submodule K V) : ℤ := dim X + dim Y - 2 * dim (X ⊓ Y)

def Between (U X W : Submodule K V) : Prop := dist U X + dist X W = dist U W

structure Split (U X W : Submodule K V) : Prop where
  common : U ⊓ W ≤ X
  pieces : (U ⊓ X) ⊔ (W ⊓ X) = X

lemma mono (h : X ≤ Y) : dim X ≤ dim Y := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

lemma dim_sup (X Y : Submodule K V) :
    dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y := by
  unfold dim
  exact_mod_cast X.finrank_sup_add_finrank_inf_eq Y

lemma equal (h : X ≤ Y) (e : dim X = dim Y) : X = Y :=
  Submodule.eq_of_le_of_finrank_eq h (Int.ofNat_inj.mp e)

theorem between_iff : Between U X W ↔ Split U X W := by
  have c : (U ⊓ X) ⊓ (W ⊓ X) = (U ⊓ W) ⊓ X := by
    rw [inf_inf_inf_comm, inf_idem]
  have f := dim_sup (U ⊓ X) (W ⊓ X)
  rw [c] at f
  have a : (U ⊓ X) ⊔ (W ⊓ X) ≤ X := sup_le inf_le_right inf_le_right
  have b : (U ⊓ W) ⊓ X ≤ U ⊓ W := inf_le_left
  unfold Between dist
  rw [inf_comm X W]
  constructor
  · intro h
    have x := mono a
    have y := mono b
    exact ⟨inf_eq_left.mp (equal b (by linarith)), equal a (by linarith)⟩
  · intro h
    rw [h.pieces, inf_eq_left.mpr h.common] at f
    linarith

omit [FiniteDimensional K V] in
theorem Split.inf (a : Split U X W) (b : Split U Y W) : Split U (X ⊓ Y) W := by
  refine ⟨le_inf a.common b.common, le_antisymm (sup_le inf_le_right inf_le_right) ?_⟩
  intro t ht
  have hx := ht.1
  have hy := ht.2
  rw [← a.pieces] at hx
  rw [← b.pieces] at hy
  obtain ⟨x,⟨xu,xx⟩,w,⟨ww,wx⟩,s⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,⟨yu,yy⟩,z,⟨zw,zy⟩,r⟩ := Submodule.mem_sup.mp hy
  have e : x - y = z - w := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm z y]
    exact s.trans r.symm
  have ux : x - y ∈ U ⊓ W :=
    ⟨U.sub_mem xu yu, e.symm ▸ W.sub_mem zw ww⟩
  have xy : x ∈ Y := (Y.sub_mem_iff_left yy).mp (b.common ux)
  have wy : w ∈ Y := by
    have ht' : x + w ∈ Y := s.symm ▸ ht.2
    exact (Y.add_mem_iff_right xy).mp ht'
  exact Submodule.mem_sup.mpr ⟨x, ⟨xu,xx,xy⟩, w, ⟨ww,wx,wy⟩, s⟩

theorem distance_sum (a : Between U X W) (b : Between U Y W) :
    dist X Y = dist (U ⊓ X) (U ⊓ Y) + dist (W ⊓ X) (W ⊓ Y) := by
  have c := between_iff.mpr ((between_iff.mp a).inf (between_iff.mp b))
  unfold Between dist at *
  rw [inf_comm X W] at a
  rw [inf_comm Y W] at b
  rw [inf_comm (X ⊓ Y) W] at c
  rw [inf_inf_inf_comm U X U Y, inf_idem, inf_inf_inf_comm W X W Y, inf_idem]
  linarith

theorem dual (X Y : Submodule K V) :
    dist X.dualAnnihilator Y.dualAnnihilator = dist X Y := by
  unfold dist dim
  rw [← Submodule.dualAnnihilator_sup_eq]
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq X
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (X ⊔ Y)
  have e := X.finrank_sup_add_finrank_inf_eq Y
  omega

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

lemma dim_prod (X : Submodule K V) (A : Submodule K V') :
    dim (X.prod A) = dim X + dim A := by
  let e : (X.prod A) ≃ₗ[K] X × A := {
    toFun := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
    invFun := fun z => ⟨(z.1,z.2),z.1.property,z.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  unfold dim
  rw [e.finrank_eq, finrank_prod, Int.natCast_add]

abbrev turn (U W X : Submodule K V) : Submodule K (Dual K V × V) :=
  (U ⊓ X).dualAnnihilator.prod (W ⊓ X)

theorem turn_isometry (a : Between U X W) (b : Between U Y W) :
    dist (turn U W X) (turn U W Y) = dist X Y := by
  rw [distance_sum a b, ← dual (U ⊓ X) (U ⊓ Y)]
  unfold turn dist
  rw [Submodule.prod_inf_prod, dim_prod, dim_prod, dim_prod]
  ring

omit [FiniteDimensional K V] in
lemma sandwich (a : Split U X W) :
    turn U W U ≤ turn U W X ∧ turn U W X ≤ turn U W W := by
  unfold turn
  have h := a.common
  rw [inf_idem, inf_idem, inf_comm W U]
  exact ⟨Submodule.prod_mono (Submodule.dualAnnihilator_anti inf_le_left)
    (le_inf inf_le_right h), Submodule.prod_mono
    (Submodule.dualAnnihilator_anti (le_inf inf_le_left h)) inf_le_left⟩

/-- The rank drop under quotient by a common subspace. -/
lemma quotient_rank (h : U ≤ X) : dim (X.map U.mkQ) + dim U = dim X := by
  have e := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq X, Submodule.map_comap_eq,
    Submodule.range_subtype, Submodule.ker_mkQ, inf_eq_right.mpr h] at e
  unfold dim
  exact_mod_cast e

theorem quotient_isometry (hx : U ≤ X) (hy : U ≤ Y) :
    dist (X.map U.mkQ) (Y.map U.mkQ) = dist X Y := by
  unfold dist
  rw [Submodule.map_inf_eq_map_inf_comap, Submodule.comap_map_mkQ, sup_eq_right.mpr hy]
  linarith [quotient_rank hx, quotient_rank hy, quotient_rank (le_inf hx hy)]

omit [FiniteDimensional K V] in
lemma inside (h : X ≤ W) : dim (X.comap W.subtype) = dim X := by
  unfold dim
  rw [← Submodule.finrank_map_subtype_eq W,
    Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]

omit [FiniteDimensional K V] in
theorem restrict_isometry (hx : X ≤ W) (hy : Y ≤ W) :
    dist (X.comap W.subtype) (Y.comap W.subtype) = dist X Y := by
  unfold dist
  rw [inside hx, inside hy, ← Submodule.comap_inf, inside (inf_le_left.trans hx)]

def trim (U W X : Submodule K V) : Submodule K (W.map U.mkQ) :=
  (X.map U.mkQ).comap (W.map U.mkQ).subtype

theorem trim_isometry (a : U ≤ X ∧ X ≤ W) (b : U ≤ Y ∧ Y ≤ W) :
    dist (trim U W X) (trim U W Y) = dist X Y := by
  unfold trim
  rw [restrict_isometry (Submodule.map_mono a.2) (Submodule.map_mono b.2),
    quotient_isometry a.1 b.1]

omit [FiniteDimensional K V] in
lemma trim_start (U W : Submodule K V) : trim U W U = ⊥ := by
  have h : U.map U.mkQ = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
    change U ≤ LinearMap.ker U.mkQ
    rw [Submodule.ker_mkQ]
  unfold trim
  rw [h]
  exact LinearMap.ker_eq_bot.mpr (W.map U.mkQ).subtype_injective

omit [FiniteDimensional K V] in
lemma trim_end (U W : Submodule K V) : trim U W W = ⊤ :=
  Submodule.comap_subtype_eq_top.mpr le_rfl

def normalize (U W X : Submodule K V) := trim (turn U W U) (turn U W W) (turn U W X)

theorem normalize_dist (a : Between U X W) (b : Between U Y W) :
    dist (normalize U W X) (normalize U W Y) = dist X Y :=
  (trim_isometry (sandwich (between_iff.mp a)) (sandwich (between_iff.mp b))).trans
    (turn_isometry a b)

omit [FiniteDimensional K V] in
theorem normalize_start (U W : Submodule K V) : normalize U W U = ⊥ :=
  trim_start _ _

omit [FiniteDimensional K V] in
theorem normalize_end (U W : Submodule K V) : normalize U W W = ⊤ :=
  trim_end _ _

omit [FiniteDimensional K V] in
lemma start (U W : Submodule K V) : Between U U W := by
  unfold Between dist
  rw [inf_idem]
  ring

omit [FiniteDimensional K V] in
lemma finish (U W : Submodule K V) : Between U W W := by
  unfold Between dist
  rw [inf_idem]
  ring

omit [FiniteDimensional K V] in
lemma origin (X : Submodule K V) : dist ⊥ X = dim X := by
  unfold dist
  rw [bot_inf_eq]
  simp [dim]

theorem normalize_dim (a : Between U X W) : dim (normalize U W X) = dist U X := by
  rw [← normalize_dist (start U W) a, normalize_start]
  exact (origin _).symm

theorem normalize_ambient (U W : Submodule K V) :
    (finrank K ((turn U W W).map (turn U W U).mkQ) : ℤ) = dist U W := by
  have h := normalize_dim (finish U W)
  rw [normalize_end] at h
  simpa [dim] using h

theorem normalize_intersection (a : Between U X W) (b : Between U Y W) :
    2 * dim (normalize U W X ⊓ normalize U W Y) = dist U X + dist U Y - dist X Y := by
  rw [← normalize_dist a b]
  have hx := normalize_dim a
  have hy := normalize_dim b
  unfold dist at *
  linarith

end
end MetricInterval
