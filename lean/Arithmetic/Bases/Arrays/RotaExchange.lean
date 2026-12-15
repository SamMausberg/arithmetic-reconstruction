import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Arithmetic.Bases.Packing.MatroidPathDef

/-!
# Simultaneous exchange in the basis rearrangement problem

Elements are labelled occurrences. Both the original colours and the
current columns partition this ground set into bases of a single matroid.
The path algorithm is independent of the matroid API. Here we show that
fundamental circuits supply its edges and that triangular exchange is sound.
-/

namespace Rota

open Matroid

variable {α ι : Type*} {M : Matroid α} {c b : α → ι} {f : α}

/-- A column, or a colour class. -/
def fiber (b : α → ι) (j : ι) : Set α := { x | b x = j }

/-- The column after the marked duplicate has been removed. -/
def shortCol (b : α → ι) (f : α) (j : ι) : Set α := { x | x ≠ f ∧ b x = j }

/-- Permitted displacement of a label at its current column. -/
def circuitStep (M : Matroid α) (b : α → ι) (f x y : α) : Prop :=
  x ∈ M.closure (shortCol b f (b y)) ∧ x ∉ shortCol b f (b y) ∧
  y ∈ M.fundCircuit x (shortCol b f (b y))

/-- Filling the gap without displacing any further label. -/
def circuitEnd (M : Matroid α) (b : α → ι) (f x : α) : Prop :=
  x ∉ M.closure (shortCol b f (b f))

lemma shortCol_indep (hb : ∀ j, M.IsBase (fiber b j)) (f : α) (j : ι) :
    M.Indep (shortCol b f j) :=
  (hb j).indep.subset (fun _ hx ↦ hx.2)

lemma shortCol_eq_of_ne {j : ι} (hj : j ≠ b f) : shortCol b f j = fiber b j := by
  ext x
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ hj (e ▸ (show b x = j from h).symm), h⟩⟩

lemma insert_shortCol (b : α → ι) (f : α) :
    insert f (shortCol b f (b f)) = fiber b (b f) := by
  ext x
  by_cases h : x = f <;> simp [shortCol, fiber, h]

lemma all_ground (hb : ∀ j, M.IsBase (fiber b j)) (x : α) : x ∈ M.E :=
  (hb (b x)).subset_ground (show x ∈ fiber b (b x) from rfl)

lemma independent_escapes {S T : Finset α}
    (hS : M.Indep (S : Set α)) (hT : M.Indep (T : Set α)) (h : S.card < T.card) :
    ∃ x ∈ T, x ∉ M.closure (S : Set α) := by
  apply (Set.not_subset (s := (T : Set α))).mp
  intro hsub
  have le := hT.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq, hS.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
    Set.encard_coe_eq_coe_finsetCard] at le
  exact h.not_ge (by exact_mod_cast le)

lemma find_outside_circuit {S C : Set α} {x : α} (hi : M.Indep C)
    (hcl : x ∈ M.closure C) (hm : x ∉ C) (hs : x ∉ M.closure S) :
    ∃ y ∈ C, y ∈ M.fundCircuit x C ∧ y ∉ S := by
  have hc := hi.fundCircuit_isCircuit hcl hm
  have hx := hc.mem_closure_diff_singleton_of_mem (M.mem_fundCircuit x C)
  have hns : ¬ (M.fundCircuit x C \ {x}) ⊆ S := fun h ↦ hs (M.closure_mono h hx)
  obtain ⟨y, ⟨hy, hne⟩, hys⟩ := Set.not_subset.mp hns
  exact ⟨y, (M.fundCircuit_subset_insert x C hy).resolve_left hne, hy, hys⟩

variable [DecidableEq α] [DecidableEq ι]

theorem edgeCover_of_bases (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ j, M.IsBase (fiber b j)) (f : α) :
    EdgeCover c b f (circuitStep M b f) (circuitEnd M b f) := by
  intro R i j _ hcard
  let S := R.filter fun y ↦ y ≠ f ∧ b y = j
  let T := R.filter fun x ↦ c x = i
  have hC := shortCol_indep hb f j
  have hS : M.Indep (S : Set α) :=
    hC.subset (fun _ h ↦ (Finset.mem_filter.mp h).2)
  have hT : M.Indep (T : Set α) :=
    (hc i).indep.subset (fun _ h ↦ (Finset.mem_filter.mp h).2)
  obtain ⟨x, hxt, hx⟩ := independent_escapes hS hT hcard
  obtain ⟨hxr, hci⟩ := Finset.mem_filter.mp hxt
  refine ⟨x, hxr, hci, ?_⟩
  by_cases hcl : x ∈ M.closure (shortCol b f j)
  · have hm : x ∉ shortCol b f j := by
      intro he
      exact hx (M.subset_closure _ hS.subset_ground (Finset.mem_filter.mpr ⟨hxr, he⟩))
    obtain ⟨y, hy, hcy, hys⟩ := find_outside_circuit hC hcl hm hx
    have hyr : y ∉ R := fun h ↦ hys (Finset.mem_filter.mpr ⟨h, hy⟩)
    refine Or.inr ⟨y, hyr, hy.1, hy.2, ?_⟩
    unfold circuitStep
    rw [hy.2]
    exact ⟨hcl, hm, hcy⟩
  · have hj : j = b f := by
      by_contra hn
      rw [shortCol_eq_of_ne hn, (hb j).closure_eq] at hcl
      exact hcl (all_ground hb x)
    subst j
    exact Or.inl ⟨rfl, hcl⟩


variable [Fintype α] [Fintype ι] {σ : Equiv.Perm α} {d : α → ℕ}

omit [Fintype ι] in
/-- If all displaced elements of a shortened column are ordered
triangularly, then every old element is spanned by the new column. -/
theorem shortCol_spanned_at (hM : ∀ x, x ∈ M.E)
    (h : Improvement c b f (circuitStep M b f) (circuitEnd M b f) σ d) (j : ι)
    (hb : M.IsBase (fiber b j)) :
    shortCol b f j ⊆ M.closure (fiber (b ∘ σ) j) := by
  let D := fiber (b ∘ σ) j
  have subsetD : D ⊆ M.closure D := M.subset_closure D (fun z _ ↦ hM z)
  suffices hmain : ∀ n : ℕ, ∀ y ∈ shortCol b f j, d y = n → y ∈ M.closure D from
    fun y hy ↦ hmain (d y) y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy heq
    by_cases hfix : σ y = y
    · exact subsetD (show b (σ y) = j by rw [hfix, hy.2])
    let x := σ.symm y
    have hx : σ x = y := σ.apply_symm_apply y
    have hnx : σ x ≠ x := by
      intro h'
      exact hfix (by rw [← hx, h']; exact h')
    have hfx : σ x ≠ f := hx ▸ hy.1
    have hs := h.step x hnx hfx
    unfold circuitStep at hs
    rw [hx, hy.2] at hs
    obtain ⟨hcl, hm, hcy⟩ := hs
    have hi : M.Indep (shortCol b f j) := hb.indep.subset fun _ h ↦ h.2
    have hc := hi.fundCircuit_isCircuit hcl hm
    have hycl := hc.mem_closure_diff_singleton_of_mem hcy
    suffices sub : M.fundCircuit x (shortCol b f j) \ {y} ⊆ M.closure D by
      rw [← M.closure_closure D]
      exact M.closure_mono sub hycl
    rintro z ⟨hz, hne⟩
    rcases M.fundCircuit_subset_insert _ _ hz with rfl | hzC
    · exact subsetD (show b (σ x) = j by rw [hx, hy.2])
    by_cases hfixz : σ z = z
    · exact subsetD (show b (σ z) = j by rw [hfixz, hzC.2])
    let w := σ.symm z
    have hw : σ w = z := σ.apply_symm_apply z
    have hnw : σ w ≠ w := fun e ↦ hfixz (by rw [← hw, e]; exact e)
    have hfw : σ w ≠ f := by rw [hw]; exact hzC.1
    have hed : b (σ x) = b (σ w) := by rw [hx, hw, hy.2, hzC.2]
    have hst : circuitStep M b f x (σ w) := by
      unfold circuitStep
      rw [hw, hzC.2]
      exact ⟨hcl, hm, hz⟩
    have hlt := (h.triangular x w hnx hnw hfx hfw hed hst).resolve_right
      (fun e ↦ hne (show z = y by rw [← hw, e, hx]))
    rw [hx, hw, heq] at hlt
    exact ih (d z) hlt z hzC rfl

omit [Fintype ι] in
theorem shortCol_spanned (hb : ∀ j, M.IsBase (fiber b j))
    (h : Improvement c b f (circuitStep M b f) (circuitEnd M b f) σ d) (j : ι) :
    shortCol b f j ⊆ M.closure (fiber (b ∘ σ) j) :=
  shortCol_spanned_at (all_ground hb) h j (hb j)

omit [DecidableEq α] in
lemma span_contains_base {C D : Set α} (hC : M.IsBase C) (hsub : C ⊆ M.closure D)
    (hsize : D.encard = M.eRank) : M.IsBase D := by
  have he : M.eRk D = M.eRank := by
    apply le_antisymm (M.eRk_le_eRank D)
    have hle := hC.indep.encard_le_eRk_of_subset hsub
    rwa [hC.encard_eq_eRank, M.eRk_closure_eq] at hle
  have hD := (Matroid.indep_iff_eRk_eq_encard_of_finite (M := M) (Set.toFinite D)).mpr
    (he.trans hsize.symm)
  exact hD.isBase_of_eRk_ge (Set.toFinite D) he.ge

omit [Fintype ι] in
theorem improve_isBase_at (hM : ∀ x, x ∈ M.E)
    (h : Improvement c b f (circuitStep M b f) (circuitEnd M b f) σ d) (j : ι)
    (hb : M.IsBase (fiber b j)) :
    M.IsBase (fiber (b ∘ σ) j) := by
  have hsize : (fiber (b ∘ σ) j).encard = M.eRank :=
    (Set.encard_preimage_of_bijective σ.bijective (fiber b j)).trans hb.encard_eq_eRank
  have hsub := shortCol_spanned_at hM h j hb
  by_cases hj : j = b f
  · subst j
    let x := σ.symm f
    have hx : σ x = f := σ.apply_symm_apply f
    have hn : σ x ≠ x := fun e ↦ h.root (by rw [← hx, e]; exact e)
    have he := h.terminal x hn hx
    have hi : M.Indep (shortCol b f (b f)) := hb.indep.subset fun _ hx ↦ hx.2
    obtain ⟨hix, hxC⟩ := (hi.notMem_closure_iff (hM x)).mp he
    have hmf : f ∉ shortCol b f (b f) := fun hf ↦ hf.1 rfl
    have hbase : M.IsBase (insert x (shortCol b f (b f))) := by
      apply hix.isBase_of_eRk_ge (Set.toFinite _)
      rw [hix.eRk_eq_encard, Set.encard_insert_of_notMem hxC,
        ← Set.encard_insert_of_notMem hmf, insert_shortCol, hb.encard_eq_eRank]
    refine span_contains_base hbase (Set.insert_subset ?_ hsub) hsize
    exact M.subset_closure _ (fun z _ ↦ hM z) (show b (σ x) = b f by rw [hx])
  · rw [shortCol_eq_of_ne hj] at hsub
    exact span_contains_base hb hsub hsize


omit [Fintype ι] in
theorem improve_isBase (hb : ∀ j, M.IsBase (fiber b j))
    (h : Improvement c b f (circuitStep M b f) (circuitEnd M b f) σ d) (j : ι) :
    M.IsBase (fiber (b ∘ σ) j) :=
  improve_isBase_at (all_ground hb) h j (hb j)

/-- A rearrangement uses each labelled occurrence once. Each destination
column is a base and no colour occurs twice in a destination column. -/
def RainbowPacking (M : Matroid α) (c : α → ι) : Prop :=
  ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
    ∀ x y, b x = b y → c x = c y → x = y

omit [DecidableEq α] [Fintype ι] in
lemma size_of_base (hc : ∀ i, M.IsBase (fiber c i)) (i : ι) :
    ((Finset.univ.filter (fun x ↦ c x = i)).card : ℕ∞) = M.eRank := by
  rw [← Set.encard_coe_eq_coe_finsetCard, ← (hc i).encard_eq_eRank]
  congr 1
  ext
  simp [fiber]

/-- Existence of a rainbow rearrangement from the purely finite path
assertion. No representability or simplicity hypothesis is used. -/
theorem packing_of_paths (hPaths : PathAssertion α ι)
    (hc : ∀ i, M.IsBase (fiber c i)) (r : ℕ) (hr : M.eRank = r)
    (hw : 4 * r ≤ Fintype.card ι + 3) : RainbowPacking M c := by
  classical
  let good := Finset.univ.filter (fun b : α → ι ↦ ∀ j, M.IsBase (fiber b j))
  have hg : good.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  obtain ⟨b, hbg, hmax⟩ := good.exists_max_image (score c) hg
  have hb := (Finset.mem_filter.mp hbg).2
  refine ⟨b, hb, ?_⟩
  intro x y he hcol
  by_contra hne
  have ub : ∀ a : α → ι, (∀ i, M.IsBase (fiber a i)) →
      ∀ i, (Finset.univ.filter (fun x ↦ a x = i)).card ≤ r := by
    intro a ha i
    exact (show (Finset.univ.filter (fun x ↦ a x = i)).card = r by
      exact_mod_cast ((size_of_base ha i).trans hr)).le
  obtain ⟨σ, d, h⟩ := hPaths r c b x _ _ hw (ub c hc) (ub b hb)
    ⟨y, Ne.symm hne, he.symm, hcol.symm⟩ (edgeCover_of_bases hc hb x)
  exact h.gain.not_ge (hmax (b ∘ σ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, improve_isBase hb h⟩))

end Rota

namespace Rota

open Matroid

variable {β ι : Type*} {M : Matroid β} {B : ι → Set β}

/-- Occurrences in a family of sets. Different rows can contain the same point. -/
abbrev Labels (B : ι → Set β) := Σ i, B i

def point (x : Labels B) : β := x.2.1

lemma row_image (B : ι → Set β) (i : ι) :
    point '' (fiber (Sigma.fst : Labels B → ι) i) = B i := by
  ext z
  constructor
  · rintro ⟨⟨j, y⟩, hj, rfl⟩
    change j = i at hj
    subst i
    exact y.2
  · intro hz
    exact ⟨⟨i, z, hz⟩, rfl, rfl⟩

lemma point_inj_row (B : ι → Set β) (i : ι) :
    Set.InjOn point (fiber (Sigma.fst : Labels B → ι) i) := by
  rintro ⟨j, x⟩ hj ⟨k, y⟩ hk heq
  change j = i at hj
  change k = i at hk
  subst j
  subst k
  have he : x = y := Subtype.ext heq
  rw [he]

lemma lift_rows (hB : ∀ i, M.IsBase (B i)) (i : ι) :
    (M.comap point).IsBase (fiber (Sigma.fst : Labels B → ι) i) := by
  have hE : ∀ x : Labels B, point x ∈ M.E := fun x ↦ (hB x.1).subset_ground x.2.2
  rw [Matroid.comap_isBase_iff, row_image]
  refine ⟨(hB i).isBasis_of_subset (hX := Set.image_preimage_subset _ _) ?_,
    point_inj_row B i, fun x _ ↦ hE x⟩
  rw [← row_image B i]
  exact Set.image_mono (fun x _ ↦ hE x)

lemma lift_rank [Nonempty ι] (hB : ∀ i, M.IsBase (B i)) :
    (M.comap (point (B := B))).eRank = M.eRank := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← (lift_rows hB i).encard_eq_eRank, ← (point_inj_row B i).encard_image, row_image,
    (hB i).encard_eq_eRank]

/-- Each point of each input row is assigned to a column. A column has no
repeated input row, no repeated point, and its underlying set is a base. -/
def Rearrangement (M : Matroid β) (B : ι → Set β) : Prop :=
  ∃ b : Labels B → ι, (∀ j, Set.InjOn Sigma.fst (fiber b j)) ∧
    (∀ j, Set.InjOn point (fiber b j)) ∧ (∀ j, M.IsBase (point '' (fiber b j)))

lemma descend_rows (hB : ∀ i, M.IsBase (B i))
    (h : RainbowPacking (M.comap point) (Sigma.fst : Labels B → ι)) :
    Rearrangement M B := by
  obtain ⟨b, hb, hc⟩ := h
  refine ⟨b, ?_, fun j ↦ (Matroid.comap_isBase_iff.mp (hb j)).2.1, ?_⟩
  · intro j x hx y hy hxy
    exact hc x y ((show b x = j from hx).trans (show b y = j from hy).symm) hxy
  · intro j
    apply (Matroid.comap_isBase_iff.mp (hb j)).1.isBase_of_isBase_subset (hB j)
    rw [← row_image B j]
    exact Set.image_mono (fun x _ ↦ (hB x.1).subset_ground x.2.2)

end Rota
