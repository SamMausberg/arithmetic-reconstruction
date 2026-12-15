import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Valuation.Basic

/-!
# The optimal guarantee for a fixed matrix of column normals

For any last basis Z, the determinant expansion of N Z gives an assignment
whose product has value at least v(det N) v(det Z). This factor is best
possible. Use the inverse as the last basis, or include a kernel vector if
N is singular. This proves the last-row step of Theorem 124.2 independently
of the construction of N.
-/

namespace ValuedProduct

open Matrix Equiv Finset

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype ι] [DecidableEq ι] (v : Valuation K Γ)

theorem determinant_term (M : Matrix ι ι K) :
    ∃ σ : Perm ι, v M.det ≤ ∏ i, v (M i (σ i)) := by
  obtain ⟨σ, _, hσ⟩ := univ.exists_max_image
    (fun τ : Perm ι => ∏ i, v (M i (τ i))) univ_nonempty
  refine ⟨σ, ?_⟩
  rw [← det_transpose, det_apply']
  apply v.map_sum_le
  intro τ hτ
  rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;>
    simpa [h, map_prod, v.map_neg] using hσ τ hτ

/-- The output product is at least the determinant of the normals times
the determinant of the last basis. No invertibility is needed here. -/
theorem assign (N Z : Matrix ι ι K) :
    ∃ σ : Perm ι, v N.det * v Z.det ≤ ∏ i, v ((N * Z) i (σ i)) := by
  rw [← map_mul, ← det_mul]
  exact determinant_term v _

private theorem identity_bound (σ : Perm ι) :
    (∏ i, v ((1 : Matrix ι ι K) i (σ i))) ≤ 1 := by
  have h : ∀ i ∈ (univ : Finset ι), v ((1 : Matrix ι ι K) i (σ i)) ≤ 1 := by
    intro i _
    rw [Matrix.one_apply]
    split <;> simp
  simpa using Finset.prod_le_prod' h

/-- Some last basis Z forces every assignment to have value at most the
guarantee. The singular case uses a nonzero kernel vector in one column. -/
theorem sharp (N : Matrix ι ι K) :
    ∃ Z : Matrix ι ι K, Z.det ≠ 0 ∧
      ∀ σ : Perm ι, (∏ i, v ((N * Z) i (σ i))) ≤ v N.det * v Z.det := by
  by_cases h : N.det = 0
  · obtain ⟨x, hx, hN⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    refine ⟨(1 : Matrix ι ι K).updateCol j x, ?_, ?_⟩
    · rw [← cramer_apply, cramer_one]
      exact hj
    intro σ
    rw [Finset.prod_eq_zero (mem_univ (σ.symm j)) ?_, h, map_zero, zero_mul]
    rw [σ.apply_symm_apply, mul_updateCol, updateCol_self, hN, Pi.zero_apply, map_zero]
  · have hi := N.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h)
    refine ⟨N⁻¹, det_ne_zero_of_left_inverse hi, fun σ => ?_⟩
    rw [← map_mul, ← det_mul, hi, det_one, map_one]
    exact identity_bound v σ

/-- The best factor guaranteed simultaneously for all last bases is
precisely the value of the determinant of the normals. -/
theorem guarantee_iff (N : Matrix ι ι K) (c : Γ) :
    (∀ Z : Matrix ι ι K, Z.det ≠ 0 →
      ∃ σ : Perm ι, c * v Z.det ≤ ∏ i, v ((N * Z) i (σ i))) ↔ c ≤ v N.det := by
  constructor
  · intro hg
    obtain ⟨Z, hz, hu⟩ := sharp v N
    obtain ⟨σ, hσ⟩ := hg Z hz
    exact le_of_mul_le_mul_right (hσ.trans (hu σ)) (v.pos_iff.mpr hz)
  · intro hc Z _
    obtain ⟨σ, hσ⟩ := assign v N Z
    exact ⟨σ, (mul_le_mul_right' hc _).trans hσ⟩

/-- Apply the determinant estimate of Theorem 124.2 to any last basis. -/
theorem last_basis (N X Y Z : Matrix ι ι K)
    (h : v 2 ^ Fintype.card ι * v X.det * v Y.det ≤ v N.det) :
    ∃ σ : Perm ι, v 2 ^ Fintype.card ι * v X.det * v Y.det * v Z.det ≤
      ∏ i, v ((N * Z) i (σ i)) := by
  obtain ⟨σ, hσ⟩ := assign v N Z
  exact ⟨σ, (mul_le_mul_right' h _).trans hσ⟩

end ValuedProduct
