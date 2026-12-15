import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Large minimum indices without local obstructions.

The first part starts at the two residue formulas for the relative and
complementary determinants in degree 2k. It proves the separation estimate
and excludes every nonzero index of absolute value smaller than I.
It also treats the inequality in the power-residue argument at all levels.
The second part formalizes the finite interpolation argument of Section 2.
It takes the field counts and the simultaneous first-moment bounds as inputs.
-/

namespace Minimum21

section Even

variable {k : ℕ} {q u A C I H : ℤ}

/-- Eliminate the common derivative in the two residue formulas. -/
theorem eliminate
    (hA : A ≡ u ^ (k * (k - 1)) [ZMOD q])
    (hC : C ≡ I * u ^ (k * k) [ZMOD q]) :
    C ^ (k - 1) ≡ I ^ (k - 1) * A ^ k [ZMOD q] := by
  have h := hC.pow (k - 1)
  rw [mul_pow, ← pow_mul, show k * k * (k - 1) = k * (k - 1) * k by ring, pow_mul] at h
  exact h.trans (Int.ModEq.refl _ |>.mul (hA.pow k).symm)

/-- An integral index in the stated window forces equality over the integers. -/
theorem separate (hI : 0 < I)
    (hj : 0 < |A * C|) (hH : |A * C| ≤ H)
    (hq : H ^ (k - 1) + I ^ (k - 1) * H ^ k < q)
    (hmod : C ^ (k - 1) ≡ I ^ (k - 1) * A ^ k [ZMOD q]) :
    C ^ (k - 1) = I ^ (k - 1) * A ^ k := by
  rw [abs_mul] at hj hH
  have hA := (Int.le_of_dvd hj (dvd_mul_right |A| |C|)).trans hH
  have hC := (Int.le_of_dvd hj (dvd_mul_left |C| |A|)).trans hH
  have hdiff : |I ^ (k - 1) * A ^ k - C ^ (k - 1)| < q := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul, abs_pow, abs_of_pos hI, abs_pow, abs_pow, add_comm]
    exact lt_of_le_of_lt (add_le_add
      (pow_le_pow_left₀ (abs_nonneg C) hC (k-1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg A) hA k)
        (pow_nonneg hI.le _))) hq
  have hdiv := Int.modEq_iff_dvd.mp hmod
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    exact hdiff.trans_le (le_abs_self q)))).symm

/-- No signed sub-minimal value survives, regardless of the signs of A and C. -/
theorem even_minimum (hk : 2 ≤ k) (hI : 0 < I)
    (hq : 2 * I ^ (2*k - 1) < q)
    (hA : A ≡ u ^ (k * (k - 1)) [ZMOD q])
    (hC : C ≡ I * u ^ (k * k) [ZMOD q])
    (hj : 0 < |A * C|) : I ≤ |A * C| := by
  by_contra! hsmall
  have hwindow : I ^ (k - 1) + I ^ (k - 1) * I ^ k < q := by
    rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]
    have hexp : I ^ (k - 1) ≤ I ^ (2*k - 1) :=
      pow_le_pow_right₀ (by omega) (by omega)
    omega
  have heq := separate hI hj hsmall.le hwindow (eliminate hA hC)
  have h := congrArg abs heq
  rw [abs_pow, abs_mul, abs_pow, abs_of_pos hI, abs_pow] at h
  rw [abs_mul] at hj hsmall
  have hCsmall := lt_of_le_of_lt (Int.le_of_dvd hj (dvd_mul_left |C| |A|)) hsmall
  have hAone : 1 ≤ |A| := by
    have hAn := abs_nonneg A
    by_contra! hlt
    have hz : |A| = 0 := by omega
    rw [hz, zero_mul] at hj
    exact lt_irrefl _ hj
  have hlow : I ^ (k - 1) ≤ I ^ (k - 1) * |A| ^ k :=
    le_mul_of_one_le_right (pow_nonneg hI.le _) (one_le_pow₀ hAone)
  exact (not_lt_of_ge (h ▸ hlow : I ^ (k - 1) ≤ |C| ^ (k - 1)))
    (pow_lt_pow_left₀ hCsmall (abs_nonneg _) (by omega))


/-- If b is the only allowed prime with nontrivial residue character, the
character identity forces v_b(A C) ≥ k. Here x = v_b(A), y = v_b(C). -/
theorem character_minimum {k ℓ x y : ℤ}
    (hk : 2 ≤ k) (hℓ : 2 * k * (k - 1) < ℓ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmod : (k - 1) * y ≡ k * (k - 1) + k * x [ZMOD ℓ]) :
    k ≤ x + y := by
  by_contra! hsmall
  have h₁ : 0 ≤ (k - 1) * y := mul_nonneg (by omega) hy
  have h₂ : (k - 1) * y < k * (k - 1) + k * x := by
    have hlt := mul_lt_mul_of_pos_left (show y < k by omega)
      (show 0 < k - 1 by omega)
    nlinarith
  have h₃ : k * (k - 1) + k * x < ℓ := by
    have hlt := mul_le_mul_of_nonneg_left (show x ≤ k - 1 by omega)
      (show 0 ≤ k by omega)
    nlinarith
  unfold Int.ModEq at hmod
  rw [Int.emod_eq_of_lt h₁ (h₂.trans h₃),
    Int.emod_eq_of_lt (h₁.trans h₂.le) h₃] at hmod
  exact h₂.ne hmod

end Even

section Cubic

/-- Finite form of the simultaneous choice of a discriminant. The distinguished
index i₀ stands for m=1. L bounds Y₁ and L·2^t bounds the first-moment sum.
The growth hypothesis is imposed at one fixed t, before averaging over d. -/
theorem cubic_interpolation {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (N Y : ι → ℝ) (t : ℕ) {C h L : ℝ}
    (hC : 0 ≤ C)
    (hy : ∀ i ∈ s, 0 ≤ Y i) (hn : ∀ i ∈ s, 0 ≤ N i)
    (hclass : h = 1 + 2 * N i₀)
    (hmax : ∀ i ∈ s, N i ≤ h * 2 ^ t)
    (hlower : (3 ^ (t-1) - 1) / 2 ≤ ∑ i ∈ s, N i)
    (hfirst : Y i₀ ≤ L) (htotal : ∑ i ∈ s, Y i ≤ L * 2 ^ t)
    (hgrowth : L * Real.sqrt ((1 + 2 * C * L ^ 2) * C) *
        (2 * Real.sqrt 2) ^ t < (3 ^ (t-1) - 1) / 2) :
    ∃ i ∈ s, C * Y i ^ 2 < N i := by
  by_contra! hbad
  have hh : h ≤ 1 + 2*C*L^2 := by
    have hbase := (hbad i₀ hi₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy i₀ hi₀) hfirst 2) hC)
    linarith
  let K := Real.sqrt ((1 + 2*C*L^2)*C) * (Real.sqrt 2)^t
  have hK : 0 ≤ K := by unfold K; positivity
  have hKsq : K^2 = ((1 + 2*C*L^2) * 2^t) * C := by
    unfold K
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm t 2,
      pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hpoint : ∀ i ∈ s, N i ≤ K * Y i := by
    intro i hi
    apply (sq_le_sq₀ (hn i hi) (mul_nonneg hK (hy i hi))).mp
    rw [mul_pow, hKsq, mul_assoc, sq (N i)]
    exact mul_le_mul ((hmax i hi).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) (hbad i hi)
      (hn i hi) (by positivity)
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hsum
  have hfinal := hlower.trans
    (hsum.trans (mul_le_mul_of_nonneg_left htotal hK))
  apply (not_lt_of_ge hfinal)
  rw [show K * (L * 2^t) = L * Real.sqrt ((1 + 2*C*L^2)*C) *
    (2 * Real.sqrt 2)^t by unfold K; rw [mul_pow]; ring]
  exact hgrowth

end Cubic

end Minimum21
