import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace Lifting

/-- The left inverse calculation after localization. Variables may be
noncommuting. Here B represents A inverse and J inverts the correction. -/
theorem inverseBlock {R : Type*} [Ring R] (P A B Q C t S J : R)
    (h : P * A + Q * C = t) (hab : A * B = 1)
    (hs : S * t = Q * C) (hj : J * (1 - S) = 1) :
    t * B = J * P := by
  have hpa : P * A = (1 - S) * t := by
    rw [sub_mul, one_mul, hs, ← h, add_sub_cancel_right]
  calc
    t * B = (J * (1 - S)) * (t * B) := by rw [hj, one_mul]
    _ = J * (((1 - S) * t) * B) := by simp only [mul_assoc]
    _ = J * P := by rw [← hpa, mul_assoc P, hab, mul_one]

/-- If the lower block is divisible by a*b and b clears the inverse,
the graph coefficients are divisible by a. -/
theorem corrected {R : Type*} [Ring R] (a b C D B W : R)
    (hC : C = a * (D * b)) (hB : b * B = W) :
    C * B = a * (D * W) := by
  rw [hC, mul_assoc, mul_assoc D, hB]

/-- The conductor inclusion controls the kernel of truncation.
M is a membership predicate for the evaluation algebra in the product. -/
theorem precision {R : Type*} [Ring R] (M : R → Prop) (s c x : R)
    (conductor : ∀ y, M (c * y))
    (kernel : ∃ y, x = s * c * y) :
    ∃ z, M z ∧ x = s * z := by
  obtain ⟨y, hy⟩ := kernel
  exact ⟨c * y, conductor y, hy.trans (mul_assoc s c y)⟩

/-- Determinant of the three-parameter symmetric matrix in Paper XV. -/
theorem normForm {R : Type*} [CommRing R] (u v w i : R)
    (hi : i ^ 2 = -1) :
    (u + i*v)*(u - i*v) - (i*w)^2 = u^2 + v^2 + w^2 := by
  calc
    _ = u^2 - i^2 * (v^2 + w^2) := by ring
    _ = _ := by rw [hi]; ring

/-- Vanishing of Hermitian pairings is equivalent to containment
of the scalar line in an alternating self-annihilating subspace.
The trace functional is tested against the conjugated scalars. -/
theorem scalarLine {K V F : Type*} [CommRing K] [Zero F]
    (L : V → Prop) (smul : K → V → V) (bar : K → K)
    (h : V → V → K) (tr : K → F)
    (sesqui : ∀ z x y, h (smul z x) y = bar z * h x y)
    (trzero : tr 0 = 0)
    (detect : ∀ t, (∀ z, tr (bar z * t) = 0) → t = 0)
    (self : ∀ x, L x ↔ ∀ y, L y → tr (h x y) = 0) (x : V) :
    (∀ z, L (smul z x)) ↔ ∀ y, L y → h x y = 0 := by
  constructor
  · intro hx y hy
    apply detect
    intro z
    rw [← sesqui]
    exact (self _).mp (hx z) y hy
  · intro hx z
    apply (self _).mpr
    intro y hy
    rw [sesqui, hx y hy, mul_zero, trzero]


end Lifting
