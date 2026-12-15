import Arithmetic.Bases.Prefix.DeltaSupport
import Arithmetic.Bases.Prefix.DeltaLastAll

/-!
# A finite support preserving all rank profiles

If a finite set of labels U is distinguished, only finitely many functions
C ↦ r(C ∪ S), for C ⊆ U, occur. Keep a basis of one S for each function.
The resulting finite support allows statements involving every subset of
the ambient matroid to be checked on a single finite restriction.
-/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {M : Matroid α} {U V : Set α} {n : ℕ}

theorem finite_profiles (hr : M.eRank = ↑n) (hu : U.Finite) :
    ∃ V : Set α, V.Finite ∧ U ⊆ V ∧ ∀ S : Set α, ∃ J ⊆ V,
      ∀ C ⊆ U, M.eRk (C ∪ J) = M.eRk (C ∪ S) := by
  classical
  let D := ↥(𝒫 U)
  letI : Finite D := finite_coe_iff.mpr hu.powerset
  have hm (A : Set α) := (M.eRk_le_eRank A).trans_eq hr
  let f (A : Set α) : Fin (n+1) :=
    ⟨(M.eRk A).toNat, Nat.lt_succ_of_le ((ENat.toNat_le_toNat (hm A)
      (ENat.coe_lt_top n).ne).trans_eq (ENat.toNat_coe n))⟩
  have hf (A : Set α) : ((f A).val : ℕ∞) = M.eRk A :=
    ENat.coe_toNat (lt_of_le_of_lt (hm A) (ENat.coe_lt_top n)).ne
  let p (S : Set α) (C : D) := f (C.val ∪ S)
  choose T hT using fun i : range p ↦ mem_range.mp i.property
  choose I hI using fun i : range p ↦ M.exists_isBasis' (T i)
  have hi : (⋃ i, I i).Finite := by
    apply finite_iUnion
    intro i
    rw [← encard_lt_top_iff,(hI i).encard_eq_eRk]
    exact lt_of_le_of_lt (hm _) (ENat.coe_lt_top n)
  refine ⟨U ∪ ⋃ i, I i,hu.union hi,subset_union_left,?_⟩
  intro S
  let i := rangeFactorization p S
  refine ⟨I i,(subset_iUnion I i).trans subset_union_right,?_⟩
  intro C hc
  have he : f (C ∪ T i) = f (C ∪ S) := congrFun (hT i) ⟨C,hc⟩
  rw [union_comm C,(hI i).eRk_eq_eRk_union,union_comm,← hf,he,hf]

lemma profiles_sum [Finite V] {C : Fin n → Set V}
    (hp : ∀ S : Set α, ∃ J ⊆ V, ∀ A ⊆ U, M.eRk (A ∪ J) = M.eRk (A ∪ S))
    (hc : ∀ i, Subtype.val '' C i ⊆ U)
    (hs : ∀ J, Rank.supported M V J ≤ ∑ i, (Rank.supported M V).over (C i) J)
    (S : Set α) :
    M.eRk S + ∑ i, M.eRk (Subtype.val '' C i) ≤
      ∑ i, M.eRk ((Subtype.val '' C i) ∪ S) := by
  obtain ⟨J,hj,h⟩ := hp S
  let D := (Subtype.val : V → α) ⁻¹' J
  have hd : Subtype.val '' D = J :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  have H := h ∅ (empty_subset _)
  rw [empty_union,empty_union] at H
  have h' := Nat.add_le_add_right (hs D) (∑ i, Rank.supported M V (C i))
  rw [← Finset.sum_add_distrib] at h'
  simp_rw [Rank.over_add] at h'
  have h'' := ENat.coe_le_coe.mpr h'
  simp only [Nat.cast_add,Nat.cast_sum,Rank.supported_cast,image_union,hd,H] at h''
  refine h''.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  exact h _ (hc i)

end Rota.Delta
