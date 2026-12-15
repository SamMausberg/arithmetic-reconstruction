import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Algebraic steps in the Fourier identification and the product of isotropic orders. -/
namespace Free15
section Slide
variable {R : Type*} [Monoid R]
/-- A central scalar in the exchange equation may be cancelled, even when
the ring of coefficients is not reduced. -/
theorem projectiveSlide {T swap a a' l r : R}
    (exchange : T * swap = a * T) (unit : a' * a = 1)
    (interchange : l * swap = swap * r) (commute : l * T = T * l)
    (central : l * a = a * l) : l * T = T * r := by
  have h : a * (l * T) = a * (T * r) := by
    calc
      a * (l * T) = l * (a * T) := by rw [← mul_assoc l, central, mul_assoc]
      _ = (l * T) * swap := by rw [← exchange, mul_assoc]
      _ = T * (swap * r) := by rw [commute, mul_assoc, interchange]
      _ = a * (T * r) := by rw [← mul_assoc, exchange, mul_assoc]
  simpa only [← mul_assoc, unit, one_mul] using congrArg (a' * ·) h

/-- Partial conjugation of the flip gives the integrand in the Fourier formula. -/
theorem exchangeIntegrand {swap left leftInv rightInv : R}
    (h : swap * leftInv = rightInv * swap) :
    left * swap * leftInv = (left * rightInv) * swap := by
  rw [mul_assoc, h, mul_assoc]

/-- The two actions used to translate and modulate the distribution of the flip. -/
theorem exchangeTranslate {swap left leftInv rightInv : R}
    (h : swap * rightInv = leftInv * swap) (unit : left * leftInv = 1) :
    left * swap * rightInv = swap := by
  rw [mul_assoc, h, ← mul_assoc, unit, one_mul]
end Slide

/-- In any associative ring, a central commutator controls the missing mixed
quadratic. The two forms of the hypothesis avoid using commutativity. -/
theorem mixedQuadratic {R : Type*} [Ring R] {x y c : R}
    (h : x*y - y*x = c) (hx : c*x = x*c) (hy : c*y = y*c) :
    x^2*y^2 - y^2*x^2 = 4*c*(x*y) - 2*c^2 := by
  have hxy : y*x = x*y-c := by rw [← h, sub_sub_cancel]
  have h2 : y*x^2 = x^2*y - 2*c*x := by
    calc
      y*x^2 = (y*x)*x := by rw [pow_two, mul_assoc]
      _ = (x*y-c)*x := by rw [hxy]
      _ = x*(x*y-c)-c*x := by rw [sub_mul, mul_assoc, hxy]
      _ = x^2*y - 2*c*x := by
        rw [mul_sub, ← hx, ← mul_assoc, ← pow_two, ← sub_add_eq_sub_sub, ← two_mul, ← mul_assoc]
  have h3 : y^2*x^2 = (x^2*y-2*c*x)*y-2*c*(x*y-c) := by
    rw [pow_two y, mul_assoc y y, h2, mul_sub, ← mul_assoc y (x^2), h2]
    rw [← mul_assoc y (2*c), ← mul_assoc y 2, mul_two, ← two_mul, mul_assoc 2 y c]
    rw [← hy, ← mul_assoc 2 c y, mul_assoc (2*c) y x, hxy]
  rw [h3, sub_mul, mul_assoc, ← pow_two y, mul_sub, ← mul_assoc (2*c) x y,
      mul_assoc 2 c c, ← pow_two c, ← mul_assoc (4*c) x y]
  simp only [two_mul, add_mul]
  rw [show (4:R) = 2+2 by norm_num]
  simp only [two_mul, add_mul]
  abel

/-- For two Lagrangians the parity and product discrepancies add to m(m-1)/2. -/
theorem pairedLoss {R : Type*} [CommRing R] (m : R) :
    (m^2-1)+(m-1)^2 = 2*m*(m-1) := by ring
end Free15

namespace Free15
open Finset
/-- Intertwining the old and new families of orthogonal idempotents.
Completeness and nilpotent proximity are needed only to prove invertibility. -/
theorem conjugateFamilies {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (P Q : ι → R) (i : ι)
    (hp : ∀ j, j ≠ i → P j * P i = 0)
    (hq : ∀ j, j ≠ i → Q i * Q j = 0)
    (pii : P i * P i = P i) (qii : Q i * Q i = Q i) :
    (∑ j, Q j * P j) * P i = Q i * (∑ j, Q j * P j) := by
  classical
  rw [sum_mul, mul_sum, sum_eq_single i, sum_eq_single i]
  · rw [mul_assoc, pii, ← mul_assoc (Q i), qii]
  · intro j _ h
    rw [← mul_assoc, hq j h, zero_mul]
  · simp
  · intro j _ h
    rw [mul_assoc, hp j h, mul_zero]
  · simp
end Free15
