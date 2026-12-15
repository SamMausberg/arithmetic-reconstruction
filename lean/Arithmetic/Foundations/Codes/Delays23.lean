import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# A time shift with unequal delays

We count once per scalar channel and per unit of delay. The first two
lemmas use no commutation relation between the two shifts. The last
theorem compares the transfer matrices of two feedback systems given
their solutions and a left inverse for the first system.
-/

namespace Delays23
open Matrix
noncomputable section

variable {K S T H X Y : Type} [Field K] [Fintype T] [DecidableEq T]
  [Fintype H] [DecidableEq H] [Fintype X] [Fintype S]

lemma difference (A B : Matrix T T K) (n : ℕ) :
    A ^ n - B ^ n = ∑ j : Fin n, A ^ (n - 1 - j.val) * (A - B) * B ^ j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, pow_succ, pow_succ,
      ← sub_add_sub_cancel (A ^ n * A) (A ^ n * B) (B ^ n * B),
      ← Matrix.mul_sub, ← Matrix.sub_mul, ih, Matrix.sum_mul]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_zero, Matrix.mul_one,
      Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have t : n - (j.val + 1) = n - 1 - j.val := by omega
    rw [t, pow_succ, Matrix.mul_assoc]

omit [DecidableEq T] [Fintype H] [DecidableEq H] in
lemma sandwich (P : Matrix H T K) (Q : Matrix T H K) (u v : T → K) :
    P * vecMulVec u v * Q = vecMulVec (P *ᵥ u) (v ᵥ* Q) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, vecMulVec_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- The placement maps may be the inclusions of individual time strings
and the reverse maps their coordinate projections. -/
def delay (P : S → Matrix H T K) (Q : S → Matrix T H K)
    (w : S → ℕ) (A : Matrix T T K) : Matrix H H K :=
  ∑ i, P i * (A ^ w i) * Q i

omit [DecidableEq H] in
lemma delay_rank (P : S → Matrix H T K) (Q : S → Matrix T H K)
    (w : S → ℕ) (A B : Matrix T T K) (u v : T → K)
    (one_change : A - B = vecMulVec u v) :
    (delay P Q w A - delay P Q w B).rank ≤ ∑ i, w i := by
  let I := Σ i, Fin (w i)
  let L : Matrix H I K := fun x ij =>
    ((P ij.1 * A ^ (w ij.1 - 1 - ij.2.val)) *ᵥ u) x
  let R : Matrix I H K := fun ij y =>
    (v ᵥ* (B ^ ij.2.val * Q ij.1)) y
  have h : delay P Q w A - delay P Q w B = L * R := by
    unfold delay
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Matrix.sub_mul, ← Matrix.mul_sub, difference A B, one_change,
      Matrix.mul_sum, Matrix.sum_mul]
    ext x y
    simp only [Matrix.sum_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (B ^ _) (Q i),
      sandwich, vecMulVec_apply]
  rw [h]
  apply le_trans (rank_mul_le_left _ _)
  apply le_trans (rank_le_card_width _)
  simp [I, Fintype.card_sigma]

theorem feedback (C : Matrix H H K) (U : Matrix H X K)
    (D E : Matrix H H K) (V W : Matrix H X K) (L : Matrix H H K)
    (O : Matrix Y H K) (F : Matrix Y X K)
    (first : V = D * (C * V + U)) (second : W = E * (C * W + U))
    (invert : L * (1 - D * C) = 1) :
    ((O * V + F) - (O * W + F)).rank ≤ (D - E).rank := by
  have step : (1 - D * C) * (V - W) = (D - E) * (C * W + U) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_sub C, Matrix.mul_sub D, Matrix.sub_mul, ← second, Matrix.mul_add]
    rw [Matrix.mul_add] at first
    conv_lhs => lhs; lhs; rw [first]
    abel
  have pass : V - W = L * ((D - E) * (C * W + U)) := by
    rw [← step, ← Matrix.mul_assoc, invert, Matrix.one_mul]
  rw [add_sub_add_right_eq_sub, ← Matrix.mul_sub, pass]
  exact (rank_mul_le_right _ _).trans
    ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

/-- The error bound counts only delays. Direct inputs to the readout
are allowed, and the feedback coefficients need not be nilpotent. -/
theorem delayed_feedback (P : S → Matrix H T K) (Q : S → Matrix T H K)
    (w : S → ℕ) (A B : Matrix T T K) (u v : T → K)
    (one_change : A - B = vecMulVec u v)
    (C : Matrix H H K) (U V W : Matrix H X K) (L : Matrix H H K)
    (O : Matrix Y H K) (F : Matrix Y X K)
    (first : V = delay P Q w A * (C * V + U))
    (second : W = delay P Q w B * (C * W + U))
    (invert : L * (1 - delay P Q w A * C) = 1) :
    ((O * V + F) - (O * W + F)).rank ≤ ∑ i, w i :=
  (feedback C U _ _ V W L O F first second invert).trans
    (delay_rank P Q w A B u v one_change)

end
end Delays23
