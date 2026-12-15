import Mathlib.Algebra.BigOperators.Ring.Finset
import Arithmetic.Bases.Prefix.DeltaTransfer
import Arithmetic.Bases.Prefix.DeltaSupport

/-! Apply the finite-support estimate to an arbitrary subset in an
    arbitrary ambient matroid by adjoining a basis of that subset.
    The schedule is unchanged. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} [Finite α] {R : Rank α} {M : Matroid β}
  {B Z : Set α} {n : ℕ} [NeZero n] {t : ZMod n → α} {f : α → α} {σ : α → β}

/-- The map σ realizes the small rank function as a spanning restriction. -/
structure Rank.Models (R : Rank α) (M : Matroid β) (σ : α → β) : Prop where
  inj : Injective σ
  eq : ∀ A, M.eRk (σ '' A) = ↑(R A)
  total : M.eRank = ↑(R univ)

namespace Rank.Models
variable (h : R.Models M σ)
include h

theorem aggregate (h₅ : 5 ≤ n) (hB : R.Base B)
    (ht : BijOn t univ B) (hf : Matched R B Z f) (hg : Tests R B t f) (S : Set β) :
    2 * M.eRk S + ∑ i, M.eRk (σ '' prefColumn B t f i) ≤
      ∑ i, M.eRk (σ '' prefColumn B t f i ∪ S) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis' S
  have hi : I.Finite := by
    rw [← encard_lt_top_iff,hI.encard_eq_eRk]
    exact lt_of_le_of_lt (M.eRk_le_eRank _) (h.total ▸ ENat.coe_lt_top _)
  let U := range σ ∪ I
  letI : Finite U := finite_coe_iff.mpr ((finite_range σ).union hi)
  let p (x : α) : U := ⟨σ x,Or.inl (mem_range_self _)⟩
  let J : Set U := Subtype.val ⁻¹' I
  let Q := Rank.supported M U
  have he (A : Set α) : Subtype.val '' (p '' A) = σ '' A := by rw [image_image]
  have hJ : Subtype.val '' J = I := image_preimage_eq_of_subset
    (by rw [Subtype.range_val]; exact subset_union_right)
  have hu : M.eRk U = M.eRank := by
    have hm := M.eRk_mono (show σ '' univ ⊆ U by rw [image_univ]; exact subset_union_left)
    rw [h.eq,← h.total] at hm
    exact (M.eRk_le_eRank _).antisymm hm
  have hq : R.Realized Q p := by
    refine ⟨fun _ _ h' ↦ h.inj (congrArg Subtype.val h'),?_⟩
    intro A
    apply ENat.coe_inj.mp
    rw [show Q (p '' A) = _ from rfl,Rank.supported_cast,he,h.eq]
  have hb : Q.Base (p '' B) := by
    have htot : Q univ = R univ := ENat.coe_inj.mp ((Rank.supported_univ hu).trans h.total)
    rw [Base,hq.eq,htot,ncard_image_of_injective B hq.inj]
    exact hB
  have hle : 2 * Q J + ∑ i, Q (p '' prefColumn B t f i) ≤
      ∑ i, Q (p '' prefColumn B t f i ∪ J) := by
    have hm := hq.aggregate h₅ hb ht hf hg J
    apply le_trans (Nat.add_le_add_right hm _)
    rw [← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun i _ ↦ Q.over_add _ _))
  have hle' := (Nat.cast_le (α := ℕ∞)).mpr hle
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Q,Rank.supported_cast,
    image_union,he,hJ,hI.eRk_eq_eRk] at hle'
  exact hle'.trans (Finset.sum_le_sum (fun i _ ↦ M.eRk_mono
    (union_subset_union_right _ hI.subset)))

omit [NeZero n] in
lemma column (h₅ : 5 ≤ n) (hB : R.Base B)
    (ht : BijOn t univ B) (hf : Matched R B Z f) (i : ZMod n) :
    M.Indep (σ '' prefColumn B t f i) ∧
      (σ '' prefColumn B t f i).ncard + 2 = n := by
  have hi := (Set.toFinite (prefColumn B t f i)).image σ
  obtain ⟨hr,hc⟩ := prefColumn_rank h₅ hB ht hf i
  refine ⟨(Matroid.indep_iff_eRk_eq_encard_of_finite hi).mpr ?_,?_⟩
  · rw [h.eq,hc,← hi.cast_ncard_eq,ncard_image_of_injective _ h.inj]
  · rw [ncard_image_of_injective _ h.inj,← hc,hr,← R.base_ncard hB,coord_card ht]

end Rank.Models
end Rota.Delta
