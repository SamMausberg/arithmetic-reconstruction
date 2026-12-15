import Arithmetic.Bases.Types.RotaDenseRank

/-! # Rounding loses only the rank of the joint uncredited part per template -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ ι : Type*} [DecidableEq α] [DecidableEq κ]
    {R : Rank α} {n k h s : ℕ} {c : α → κ} {a : κ → ℕ}
    {A : Mix R c a n k s h} {P : Projection R n}

lemma rank_biUnion (R : Rank α) (S : ι → Finset α) (I : Finset ι) :
    R (I.biUnion S) ≤ ∑ i ∈ I, R (S i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (R.subadd _ _).trans (Nat.add_le_add_left ih _)

private lemma pointwise (A : Mix R c a n k s h) (D : ∀ i, Pick P (A.M i))
    (U : Finset α) (hu : ∀ i, A.M i \ (D i).D ⊆ U) (x : α) :
    ∑ i, (if x ∈ (D i).D then A.w i else 0) ≤
      (∑ i, (if x ∈ (D i).D then (A.f i x : ℝ) else 0)) +
      ∑ i, (if x ∈ (D i).D ∩ U then (1:ℝ) else 0) := by
  by_cases hx : x ∈ U
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases he : x ∈ (D i).D
    · have hh := (abs_le.mp (A.close i x ((D i).sub he))).1
      simp only [mem_inter,he,hx,and_self,if_true]
      linarith
    · simp [he]
  · have he (i : Fin h) : x ∈ (D i).D ↔ x ∈ A.M i :=
      ⟨fun h ↦ (D i).sub h,fun h ↦ by_contra fun h' ↦ hx (hu i (mem_sdiff.mpr ⟨h,h'⟩))⟩
    simp only [mem_inter,hx,and_false,if_false,sum_const_zero,add_zero,he,A.exact_w]
    exact le_of_eq (by exact_mod_cast (A.exact_f x).symm)

lemma rounding [Fintype α] (A : Mix R c a n k s h) (D : ∀ i, Pick P (A.M i)) :
    s * P.q ≤ (∑ i, ∑ x ∈ (D i).D, A.f i x) + h * ∑ i, (D i).t := by
  let U := univ.biUnion (fun i ↦ A.M i \ (D i).D)
  have hu (i : Fin h) : A.M i \ (D i).D ⊆ U := fun _ h ↦ mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have hb (i : Fin h) : ((D i).D ∩ U).card ≤ ∑ j, (D j).t := by
    rw [← (D i).base.subrank P.bound inter_subset_left]
    exact (P.r.mono inter_subset_right).trans (rank_biUnion P.r _ _)
  have hw := sum_le_sum (s := univ) (fun x _ ↦ pointwise A D U hu x)
  rw [sum_add_distrib,sum_comm,sum_comm (γ := α) (f := fun x i ↦
    if x ∈ (D i).D then (A.f i x : ℝ) else 0),
    sum_comm (γ := α) (f := fun x i ↦ if x ∈ (D i).D ∩ U then (1:ℝ) else 0)] at hw
  simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    show ∀ i, (D i).D.card = P.q from fun i ↦ (D i).base.size] at hw
  rw [← mul_sum,A.mass,mul_comm (P.q : ℝ)] at hw
  have hh : s * P.q ≤ (∑ i, ∑ x ∈ (D i).D, A.f i x) + ∑ i, ((D i).D ∩ U).card := by
    exact_mod_cast hw
  have hu' := sum_le_sum (s := univ) (fun i _ ↦ hb i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu'
  exact hh.trans (Nat.add_le_add_left hu' _)

end Rota.Dense
