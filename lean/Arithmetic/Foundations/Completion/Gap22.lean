import Mathlib.Tactic
import Mathlib.Data.Matrix.Block

/-!
# Rigidity and border rigidity

The two strata of the extremal calculation, the pivot step for actual
matrices, and the covering argument for the rectangular closedness problem.
-/
namespace Gap22

/-- A factorization of the perturbed completion. -/
theorem pivot {K I J L : Type*} [Field K] [Fintype I] [DecidableEq I]
    (P Q : Matrix I I K) (B : Matrix I J K) (C : Matrix L I K)
    (inverse : P * Q = 1) :
    Matrix.fromBlocks P B C (C * Q * B) =
      (Matrix.of (fun i k => Sum.elim (fun a => P a k) (fun a => C a k) i)) *
        (Matrix.of (fun k j => Sum.elim (fun b => (1 : Matrix I I K) k b)
          (fun b => (Q * B) k b) j)) := by
  ext i j
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change P a b = (P * (1 : Matrix I I K)) a b
      rw [Matrix.mul_one]
    | inr b =>
      change B a b = (P * (Q * B)) a b
      rw [← Matrix.mul_assoc, inverse, Matrix.one_mul]
  | inr a =>
    cases j with
    | inl b =>
      change C a b = (C * (1 : Matrix I I K)) a b
      rw [Matrix.mul_one]
    | inr b =>
      change (C * Q * B) a b = (C * (Q * B)) a b
      rw [Matrix.mul_assoc]

theorem balance (a x : ℤ) : x*(a-x) ≤ a^2/4 := by
  have h : 4*(x*(a-x)) ≤ a^2 := by nlinarith [sq_nonneg (a-2*x)]
  omega

theorem edit (a d : ℤ) :
    (a-a/2)*(d-a/2) + (a/2)*d = a*d - a^2/4 := by
  have : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
  have eq : 4*((a/2)*(a-a/2)) ≤ a^2 ∧ a^2 ≤ 4*((a/2)*(a-a/2))+1 := by
    rcases this with h | h <;>
      constructor <;> nlinarith [congrArg (fun z : ℤ => z^2) h,
        congrArg (fun z : ℤ => z*(a/2)) h]
  have : (a/2)*(a-a/2) = a^2/4 := by omega
  rw [← this]
  ring

theorem upper_step {q l : ℤ} (le : l ≤ q) (pos : 1 ≤ l) :
    q-(l-1)+(l-1)*q-(l-1)^2/4 ≤ q-l+l*q-l^2/4 := by
  by_cases h : l = 1
  · subst l
    simp
    omega
  have hh : l^2 ≤ (l-1)^2 + 4*(q-1) := by
    have : 2 ≤ l := by omega
    nlinarith
  simp only [sub_mul, one_mul]
  omega

theorem high {q z x : ℤ} (nonneg : 0 ≤ q) (le : q ≤ z) :
    q^2-q^2/4 ≤ z^2-q^2 + (q-x)*(z-x) + q*max 0 (q-z+x) := by
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (q-z+x)) nonneg
  have mono : q^2 ≤ z^2 := by nlinarith
  have floor : q^2-q^2/4 ≤ z^2-z^2/4 := by omega
  nlinarith [balance z x]

theorem low {r q j x : ℤ} (le : r < q) (hj : 0 ≤ j) (hx : 0 ≤ x) :
    q-r+r*q-r^2/4 ≤
      (r-x)*(q-j-x)+q*(j+x)+max 0 (q-r-j) := by
  nlinarith [balance r x, le_max_right 0 (q-r-j),
    mul_nonneg hj hx, mul_nonneg hj (show 0 ≤ q-r-1 by omega)]

/-- Every deficient rectangle on the staircase forces a deficiency
on one of its two sides. The two largest deficiencies cover the steps. -/
theorem stairs {l p q : ℕ}
    (test : ∀ i j : ℕ, i ≥ 1 → j ≥ 1 → i+j = l+1 → i ≤ p ∨ j ≤ q) :
    l ≤ p + q := by
  by_contra! h
  have := test (p+1) (l-p) (by omega) (by omega) (by omega)
  omega

end Gap22
