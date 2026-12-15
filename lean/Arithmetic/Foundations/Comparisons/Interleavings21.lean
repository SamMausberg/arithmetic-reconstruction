import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Interleavings given by two zero patterns

Section 2 of *Which spaces of interleavings occur?*.
The rectangular blocks can have arbitrary sizes. No division by a nonzero
element of the coefficient ring is used. The inverse of a block is always
an explicit argument. The construction of the persistence modules and
the diagonal simulation are separate arguments in the paper.
-/

namespace Interleavings21
open Matrix
variable {I K R : Type} [Fintype I] [Fintype K]
  [DecidableEq I] [DecidableEq K] [CommRing R]

variable {D E : Matrix I I R} {P V : Matrix I K R}
  {Q U : Matrix K I R} {S T : Matrix K K R}

/-- The four equations used to recover the free blocks. -/
theorem equations
    (h : fromBlocks D P U S * fromBlocks E V Q T = 1) :
    D * E = 1 - P * Q ∧ D * V = -(P * T) ∧
    T * U = -(Q * D) ∧ T * S = 1 - Q * P := by
  have g := Matrix.mul_eq_one_comm.mp h
  rw [fromBlocks_multiply, ← fromBlocks_one] at h g
  have a := congrArg Matrix.toBlocks₁₁ h
  have b := congrArg Matrix.toBlocks₁₂ h
  have c := congrArg Matrix.toBlocks₂₁ g
  have d := congrArg Matrix.toBlocks₂₂ g
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at a b c d
  exact ⟨eq_sub_of_add_eq a, eq_neg_of_add_eq_zero_left b,
    eq_neg_of_add_eq_zero_right c, eq_sub_of_add_eq' d⟩

/-- A pure partner on a marked axis supplies a unit off the diagonal.
This forces every diagonal pivot to be a unit even over rings with zero divisors. -/
theorem force_pivots {d : I → R}
    (h : fromBlocks (diagonal d) P U S * fromBlocks E V Q T = 1)
    (pure : ∀ i, ∃ j, i ≠ j ∧ IsUnit ((P * Q) i j)) :
    ∀ i, IsUnit (d i) := by
  intro i
  obtain ⟨j, hij, hu⟩ := pure i
  have x := congrArg (fun M : Matrix I I R => M i j) (equations h).1
  simp only [diagonal_mul, sub_apply, one_apply, if_neg hij, zero_sub] at x
  exact isUnit_of_mul_isUnit_left (x.symm ▸ hu.neg : IsUnit (d i * E i j))

theorem entry_iff {d : I → R}
    (h : fromBlocks (diagonal d) P U S * fromBlocks E V Q T = 1)
    (units : ∀ i, IsUnit (d i)) (i j : I) :
    E i j = 0 ↔ (P * Q) i j = (1 : Matrix I I R) i j := by
  have x := congrArg (fun M : Matrix I I R => M i j) (equations h).1
  simp only [diagonal_mul, sub_apply] at x
  rw [← (units i).mul_right_eq_zero, x, sub_eq_zero, eq_comm]

/-- Once D has a right inverse, the Schur complement is a right inverse of T. -/
theorem lower_unit {D' : Matrix I I R}
    (h : fromBlocks D P U S * fromBlocks E V Q T = 1)
    (hd : D * D' = 1) :
    T * (S - U * D' * P) = 1 := by
  obtain ⟨_, _, c, d⟩ := equations h
  rw [Matrix.mul_sub, d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c,
    Matrix.neg_mul, Matrix.mul_assoc Q, hd, Matrix.mul_one,
    Matrix.neg_mul, sub_neg_eq_add, sub_add_cancel]

theorem recovery {D' : Matrix I I R} {T' : Matrix K K R}
    (h : fromBlocks D P U S * fromBlocks E V Q T = 1)
    (hd : D' * D = 1) (ht : T' * T = 1) :
    E = D' * (1 - P * Q) ∧ V = -(D' * P * T) ∧
    U = -(T' * Q * D) ∧ S = T' * (1 - Q * P) := by
  obtain ⟨a, b, c, d⟩ := equations h
  constructor
  · rw [← a, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_neg, ← b, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_neg, ← c, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  · rw [← d, ← Matrix.mul_assoc, ht, Matrix.one_mul]

/-- Conversely every P,Q and every choice of the two invertible blocks
gives a two-sided inverse, since one-sided inverses suffice here. -/
theorem realization (P : Matrix I K R) (Q : Matrix K I R)
    {D' : Matrix I I R} {T' : Matrix K K R}
    (hd : D * D' = 1) (ht : T' * T = 1) :
    fromBlocks D P (-(T' * Q * D)) (T' * (1 - Q * P)) *
      fromBlocks (D' * (1 - P * Q)) (-(D' * P * T)) Q T = 1 := by
  have cancel : -(T' * Q * D) * (D' * (1 - P * Q)) +
      T' * (1 - Q * P) * Q = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc (T' * Q), ← Matrix.mul_assoc D, hd,
      Matrix.one_mul, Matrix.mul_assoc T', Matrix.mul_assoc T']
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [fromBlocks_multiply, cancel]
  rw [← Matrix.mul_assoc D, hd, Matrix.one_mul, sub_add_cancel,
    Matrix.mul_neg, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hd,
    Matrix.one_mul, neg_add_cancel]
  have endblock : -(T' * Q * D) * -(D' * P * T) + T' * (1 - Q * P) * T = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc (T' * Q),
      ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hd, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc T' Q,
      Matrix.mul_assoc T' (Q * P), Matrix.mul_assoc Q P, add_sub_cancel, ht]
  rw [endblock, fromBlocks_one]

/-- On the normalized slice no auxiliary choices remain. -/
theorem normalized :
    fromBlocks 1 P U S * fromBlocks E V Q 1 = 1 ↔
    E = 1 - P * Q ∧ V = -P ∧ U = -Q ∧ S = 1 - Q * P := by
  constructor
  · intro h
    simpa using equations h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simpa using realization P Q (D := 1) (D' := 1) (T := 1) (T' := 1)
      (by simp) (by simp)

/-- The last two incidence checks in affine coordinates. -/
theorem affine_arithmetic (x y z : R) :
    (x * 1 + y * 1 + 1 * (-z) = 0 ↔ x + y = z) ∧
    (x * (-y) + z * 1 + 1 * 0 = 0 ↔ x * y = z) := by
  simp [← sub_eq_add_neg, sub_eq_zero, neg_add_eq_zero]

end Interleavings21
