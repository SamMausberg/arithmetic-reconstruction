import Arithmetic.Arrangements.Triples.TripleCost

/-!
The subspace minimization in the pencil theorem. The two explicit
constructions give the same minimum over a single cut space and over
intermediate triples. This part uses only dimensions of subspaces.
-/
noncomputable section
namespace TripleDefect
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev dim (A : Submodule K V) := finrank K A
def total (Y : Triple K V) := Y.A ⊔ (Y.B ⊔ Y.C)
def core (Y : Triple K V) := Y.A ⊓ Y.B ⊓ Y.C
def price (Y : Triple K V) := dim (total Y) - dim (core Y) + defect Y
def loss (A B : Submodule K V) := dim A - dim (A ⊓ B)
def cut (L U : Triple K V) (W : Submodule K V) :=
  loss L.A W + loss L.B W + loss L.C W + loss W U.A + loss W U.B + loss W U.C

def intermediate (L U : Triple K V) (W : Submodule K V) : Triple K V :=
  ⟨L.A ⊔ (W ⊓ U.A),L.B ⊔ (W ⊓ U.B),L.C ⊔ (W ⊓ U.C)⟩

def pairs (Y : Triple K V) := (Y.A ⊓ Y.B) ⊔ (Y.A ⊓ Y.C) ⊔ (Y.B ⊓ Y.C)

variable {L U Y : Triple K V}

theorem intermediate_between (h : Below L U) (W : Submodule K V) :
    Between L U (intermediate L U W) :=
  ⟨⟨le_sup_left,le_sup_left,le_sup_left⟩,
    ⟨sup_le h.a inf_le_right,sup_le h.b inf_le_right,sup_le h.c inf_le_right⟩⟩

variable [FiniteDimensional K V]

theorem price_balance (Y : Triple K V) :
    price Y + dim (Y.A ⊓ Y.B) + dim (Y.A ⊓ Y.C) + dim (Y.B ⊓ Y.C) = size Y := by
  have h1 := finrank_sup_add_finrank_inf_eq Y.A (Y.B ⊔ Y.C)
  have h2 := finrank_sup_add_finrank_inf_eq Y.B Y.C
  have h3 := finrank_sup_add_finrank_inf_eq (Y.A ⊓ Y.B) (Y.A ⊓ Y.C)
  rw [show Y.A ⊓ Y.B ⊓ (Y.A ⊓ Y.C) = Y.A ⊓ Y.B ⊓ Y.C by order] at h3
  have h4 := finrank_mono (den_le Y)
  have h5 := finrank_mono (show core Y ≤ total Y by unfold core total; order)
  unfold price dim size defect
  unfold total core num den at *
  omega

theorem loss_balance (A B : Submodule K V) : loss A B + dim (A ⊓ B) = dim A :=
  Nat.sub_add_cancel (finrank_mono inf_le_left)

theorem layer_balance (A B W : Submodule K V) (h : A ≤ B) :
    dim (A ⊔ (W ⊓ B)) = loss A W + dim (W ⊓ B) := by
  have e := finrank_sup_add_finrank_inf_eq A (W ⊓ B)
  rw [show A ⊓ (W ⊓ B) = A ⊓ W by order] at e
  have l := loss_balance A W
  unfold dim at *
  omega

theorem overlap {A B Y Z W : Submodule K V} (ha : W ⊓ A ≤ Y) (hb : W ⊓ B ≤ Z) :
    dim (W ⊓ A) + dim (W ⊓ B) ≤ dim W + dim (Y ⊓ Z) := by
  unfold dim
  rw [← finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (finrank_mono (sup_le inf_le_left inf_le_left))
    (finrank_mono (inf_le_inf ha hb))

/-- A cut space gives an intermediate triple at no greater price. -/
theorem price_le_cut (h : Below L U) (W : Submodule K V) :
    price (intermediate L U W) ≤ cut L U W := by
  let Y := intermediate L U W
  have a : W ⊓ U.A ≤ Y.A := le_sup_right
  have b : W ⊓ U.B ≤ Y.B := le_sup_right
  have c : W ⊓ U.C ≤ Y.C := le_sup_right
  have ab := overlap a b
  have ac := overlap a c
  have bc := overlap b c
  have la : dim Y.A = loss L.A W + dim (W ⊓ U.A) := layer_balance _ _ _ h.a
  have lb : dim Y.B = loss L.B W + dim (W ⊓ U.B) := layer_balance _ _ _ h.b
  have lc : dim Y.C = loss L.C W + dim (W ⊓ U.C) := layer_balance _ _ _ h.c
  have ua := loss_balance W U.A
  have ub := loss_balance W U.B
  have uc := loss_balance W U.C
  have p := price_balance Y
  change price Y ≤ _
  unfold cut
  unfold size at p
  unfold dim at *
  omega

theorem contribution {A B Y X W : Submodule K V} (ha : A ≤ Y) (hb : Y ≤ B)
    (hx : X ≤ Y) (hw : X ≤ W) :
    loss A W + loss W B + 2 * dim X ≤ dim Y + dim W := by
  have l := loss_balance A W
  have u := loss_balance W B
  have e := finrank_sup_add_finrank_inf_eq A W
  have f := finrank_sup_add_finrank_inf_eq Y W
  have g := finrank_mono (show A ⊔ W ≤ Y ⊔ W from sup_le_sup ha le_rfl)
  have q := finrank_mono (le_inf hx hw)
  have r := finrank_mono (le_inf hw (hx.trans hb))
  unfold dim at *
  omega

/-- The span of the pairwise intersections gives a cut at no greater cost. -/
theorem cut_le_price (h : Between L U Y) : cut L U (pairs Y) ≤ price Y := by
  let X := Y.A ⊓ Y.B
  let Z := Y.A ⊓ Y.C
  let T := Y.B ⊓ Y.C
  let W := X ⊔ Z ⊔ T
  have a := contribution (X:=X ⊔ Z) (W:=W) h.lo.a h.hi.a
    (by unfold X Z; order) le_sup_left
  have b := contribution (X:=X ⊔ T) (W:=W) h.lo.b h.hi.b
    (by unfold X T; order) (by unfold W; order)
  have c := contribution (X:=Z ⊔ T) (W:=W) h.lo.c h.hi.c
    (by unfold Z T; order) (by unfold W; order)
  have ea := finrank_sup_add_finrank_inf_eq X Z
  have eb := finrank_sup_add_finrank_inf_eq X T
  have ec := finrank_sup_add_finrank_inf_eq Z T
  have ew := finrank_sup_add_finrank_inf_eq (X ⊔ Z) T
  rw [show X ⊓ Z = core Y by unfold X Z core; order] at ea
  rw [show X ⊓ T = core Y by unfold X T core; order] at eb
  rw [show Z ⊓ T = core Y by unfold Z T core; order] at ec
  have ed := finrank_mono (show core Y ≤ (X ⊔ Z) ⊓ T by unfold core X T; order)
  have ep : price Y + dim X + dim Z + dim T = size Y := price_balance Y
  change cut L U W ≤ _
  unfold cut
  unfold size at ep
  unfold dim at *
  unfold W at a b c ⊢
  omega

def cuts (L U : Triple K V) : Set ℕ := Set.range (cut L U)
def prices (L U : Triple K V) : Set ℕ := {d | ∃ Y, Between L U Y ∧ price Y = d}

/-- The two elementary minimizations in the pencil theorem coincide. -/
theorem cut_identity (h : Below L U) : sInf (cuts L U) = sInf (prices L U) := by
  classical
  have e : ∃ n, n ∈ cuts L U := ⟨_,⊥,rfl⟩
  obtain ⟨W,hw⟩ := Nat.find_spec e
  have lb : IsLeast (cuts L U) (cut L U W) := by
    refine ⟨⟨W,rfl⟩,fun d hd => hw.le.trans ?_⟩
    exact Nat.find_min' e hd
  have hp (Y : Triple K V) (hy : Between L U Y) : cut L U W ≤ price Y :=
    (lb.2 ⟨pairs Y,rfl⟩).trans (cut_le_price hy)
  have hi := intermediate_between h W
  have least : IsLeast (prices L U) (cut L U W) :=
    ⟨⟨_,hi,le_antisymm (price_le_cut h W) (hp _ hi)⟩,by rintro _ ⟨Y,hy,rfl⟩; exact hp Y hy⟩
  rw [lb.csInf_eq,least.csInf_eq]

omit [FiniteDimensional K V] in
theorem price_normalized (h : Between L U Y) (hs : total L = ⊤) (ht : core U = ⊥) :
    price Y = finrank K V + defect Y := by
  have s : total Y = ⊤ := top_unique (hs.ge.trans
    (sup_le_sup h.lo.a (sup_le_sup h.lo.b h.lo.c)))
  have t : core Y = ⊥ := bot_unique
    ((inf_le_inf (inf_le_inf h.hi.a h.hi.b) h.hi.c).trans ht.le)
  rw [price,s,t,dim,dim,finrank_top,finrank_bot,Nat.sub_zero]

/-- With spanning lower labels and zero common upper intersection,
the least cut equals the least coordinate cost whenever it is finite. -/
theorem cut_eq_cost (h : Below L U) (hs : total L = ⊤) (ht : core U = ⊥)
    (hf : ∃ c, Realizes L U c) : sInf (cuts L U) = sInf (costs L U) := by
  obtain ⟨Y,hy,_,hd,hc⟩ := attained h hf
  have hp : IsLeast (prices L U) (price Y) := by
    refine ⟨⟨Y,hy,rfl⟩,?_⟩
    rintro _ ⟨Z,hz,rfl⟩
    rw [price_normalized hy hs ht,price_normalized hz hs ht]
    exact Nat.add_le_add_left (hd.2 ⟨Z,hz,rfl⟩) _
  rw [cut_identity h,hp.csInf_eq,hc.csInf_eq,price_normalized hy hs ht]

/-- The criterion for n coordinates does not assume feasibility. -/
theorem cut_eq_dim_iff (h : Below L U) (hs : total L = ⊤) (ht : core U = ⊥) :
    sInf (cuts L U) = finrank K V ↔ Realizes L U (finrank K V) := by
  classical
  constructor
  · intro he
    have hp : (prices L U).Nonempty :=
      ⟨_,L,⟨⟨le_rfl,le_rfl,le_rfl⟩,h⟩,rfl⟩
    obtain ⟨Y,hy,ey⟩ := Nat.sInf_mem hp
    rw [cut_identity h] at he
    have hz : defect Y = 0 := by
      rw [price_normalized hy hs ht,he] at ey
      omega
    have hk : Kills Y Y := by
      apply (eq_of_le_of_finrank_le (den_le Y) (Nat.sub_eq_zero_iff_le.mp hz)).ge
    have r := upper hy ((num_mono hy.lo).trans hk)
    rwa [hz,Nat.add_zero] at r
  · intro r
    have hf := Exists.intro _ r
    obtain ⟨Y,_,_,_,hc⟩ := attained h hf
    rw [cut_eq_cost h hs ht hf,hc.csInf_eq]
    have := hc.2 (show finrank K V ∈ costs L U from r)
    omega

end TripleDefect
