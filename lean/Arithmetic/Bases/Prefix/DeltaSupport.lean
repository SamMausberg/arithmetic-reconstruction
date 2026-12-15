import Arithmetic.Bases.Prefix.DeltaRows

/-! Work on a finite support, so the ambient matroid may have any number
    of elements. A support keeps the row sets and the ranks of every
    specified level. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} {n : ℕ} {F : ℕ → Set α} {B : ι → Set α}
  {M : Matroid α} {U : Set α}

namespace Rank

lemma image_rank_lt (M : Matroid α) (U : Set α) [Finite U] (A : Set U) :
    M.eRk (Subtype.val '' A) < ⊤ :=
  lt_of_le_of_lt (M.eRk_le_encard _) ((Set.toFinite A).image Subtype.val).encard_lt_top

/-- Restrict an arbitrary matroid to a finite set of labels. -/
def supported (M : Matroid α) (U : Set α) [Finite U] : Rank U where
  val A := (M.eRk (Subtype.val '' A)).toNat
  mono := by
    intro A B h
    exact ENat.toNat_le_toNat (M.eRk_mono (image_mono h)) (image_rank_lt M U B).ne
  cap A := by
    apply ENat.coe_le_coe.mp
    rw [ENat.coe_toNat (image_rank_lt M U A).ne,
      ← ncard_image_of_injective A Subtype.val_injective,
      ((Set.toFinite A).image Subtype.val).cast_ncard_eq]
    exact M.eRk_le_encard _
  sub A B := by
    apply ENat.coe_le_coe.mp
    rw [Nat.cast_add,Nat.cast_add]
    simp_rw [ENat.coe_toNat (image_rank_lt M U _).ne]
    rw [image_inter Subtype.val_injective,image_union]
    exact M.eRk_inter_add_eRk_union_le _ _

variable [Finite U]

lemma supported_cast (M : Matroid α) (A : Set U) :
    ((supported M U A : ℕ) : ℕ∞) = M.eRk (Subtype.val '' A) :=
  ENat.coe_toNat (image_rank_lt M U A).ne

lemma supported_univ (hU : M.eRk U = M.eRank) :
    ((supported M U univ : ℕ) : ℕ∞) = M.eRank := by
  rw [supported_cast,image_univ,Subtype.range_val,hU]

lemma supported_base (hU : M.eRk U = M.eRank) (A : Set U) :
    (supported M U).Base A ↔ M.IsBase (Subtype.val '' A) := by
  have hf := (Set.toFinite A).image Subtype.val
  constructor
  · intro h
    have hi : M.Indep (Subtype.val '' A) := by
      apply (Matroid.indep_iff_eRk_eq_encard_of_finite hf).mpr
      rw [← supported_cast,h.2,← hf.cast_ncard_eq,ncard_image_of_injective A Subtype.val_injective]
    exact hi.isBase_of_eRk_ge hf (by rw [← supported_cast,h.1,supported_univ hU])
  · intro h
    constructor
    · apply ENat.coe_inj.mp
      rw [supported_cast,supported_univ hU,h.eRk_eq_eRank]
    · apply ENat.coe_inj.mp
      rw [supported_cast,h.indep.eRk_eq_encard,← hf.cast_ncard_eq,
        ncard_image_of_injective A Subtype.val_injective]

end Rank

/-- The support keeps only finitely many points of a possibly infinite
    level of the flag. -/
theorem finite_support [Finite ι] (s : ι) (hr : M.eRank = ↑n) (hb : ∀ i, M.IsBase (B i))
    (F : ℕ → Set α) (k : ℕ) :
    ∃ U : Set α, U.Finite ∧ M.eRk U = M.eRank ∧ (∀ i, B i ⊆ U) ∧
      ∀ j ≤ k, M.eRk (F j ∩ U) = M.eRk (F j) := by
  have hB : (⋃ i, B i).Finite := by
    apply finite_iUnion
    intro i
    rw [← encard_lt_top_iff,(hb i).encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  choose I hI using fun j : Fin (k+1) ↦ M.exists_isBasis' (F j.val)
  have hi : (⋃ j, I j).Finite := by
    apply finite_iUnion
    intro j
    rw [← encard_lt_top_iff,(hI j).encard_eq_eRk]
    exact lt_of_le_of_lt (M.eRk_le_eRank _) (hr ▸ ENat.coe_lt_top _)
  let U := (⋃ i, B i) ∪ (⋃ j, I j)
  have hu (i : ι) : B i ⊆ U := (subset_iUnion B i).trans subset_union_left
  have he : M.eRk U = M.eRank :=
    (M.eRk_le_eRank U).antisymm ((hb s).eRk_eq_eRank.ge.trans (M.eRk_mono (hu s)))
  refine ⟨U,hB.union hi,he,hu,?_⟩
  intro j hj
  let a : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hs : I a ⊆ F j ∩ U :=
    subset_inter (hI a).subset ((subset_iUnion I a).trans subset_union_right)
  exact (M.eRk_mono inter_subset_left).antisymm
    ((hI a).eRk_eq_eRk.ge.trans (M.eRk_mono hs))

end Rota.Delta
