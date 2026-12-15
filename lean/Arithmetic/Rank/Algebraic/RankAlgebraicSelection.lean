import Arithmetic.Rank.Algebraic.RankAlgebraicDecay

/-!
Apply the contracting recurrence to all subsets of the coordinates
simultaneously. The resulting constant does not depend on the subset.
-/
namespace RankAlgebraic.Recurrence
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι] (S : Recurrence ι) (H : Finset ι)

def weight := ∑ i ∈ H, S.v i
def select (i : ι) : ℝ := (if i ∈ H then 1 else 0) - S.weight H

theorem weight_bounds : 0 ≤ S.weight H ∧ S.weight H ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => (S.pos i).le),?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
    (fun i _ _ => (S.pos i).le)).trans_eq S.sum

theorem select_sum (x : ι → ℝ) :
    ∑ i, S.select H i * x i = ∑ i ∈ H, x i - S.weight H * ∑ i, x i := by
  simp [select,sub_mul,ite_mul,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem select_perp : ∑ i, S.select H i * S.v i = 0 := by
  rw [S.select_sum,S.sum,mul_one,weight,sub_self]

theorem select_bound : mass (S.select H) ≤ Fintype.card ι := by
  have hu (i : ι) : |S.select H i| ≤ 1 := by
    unfold select
    rw [abs_le]
    split <;> constructor <;> linarith only [S.weight_bounds H]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans
  simp

variable {S} [Nonempty ι] {x : ℕ → ι → ℝ} {N D : ℝ}

theorem Bounded.selection (h : S.Bounded x N D) {y a b : ℝ}
    (hs : |y - ∑ i ∈ H, x 0 i| ≤ a) (ht : |∑ i, x 0 i - N| ≤ b) :
    |y - S.weight H * N| ≤ a + Fintype.card ι * (2*D) + b := by
  have hb := h.estimate (S.select_perp H)
  rw [S.select_sum] at hb
  have hd := h.error_nonneg
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (S.select_bound H) (by positivity))
  have hi : |S.weight H * (∑ i, x 0 i - N)| ≤ b := by
    rw [abs_mul,abs_of_nonneg (S.weight_bounds H).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (S.weight_bounds H).2).trans ht
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hs,abs_le.mp hb',abs_le.mp hi]

end
end RankAlgebraic.Recurrence
