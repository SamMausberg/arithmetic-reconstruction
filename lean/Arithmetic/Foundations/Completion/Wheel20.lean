import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# The five-cycle rim of the six-vertex wheel

For the unit-weight rim with diagonal a,b,c,d,e, a kernel vector
extending by zero at the hub must also have coordinate sum zero.
Two such vectors independent on the first edge force the diagonal
to be constant and its value to solve t² - t - 1 = 0.
Conversely a root gives these vectors and a preimage of the hub column.
For a weighted rim the normalized determinant equations give an arbitrary
monic quadratic. This last calculation needs only a commutative ring.
-/

namespace Wheel20
section Unit
variable {k : Type*} [Field k] {a b c d e : k}

/-- The five row equations with constant right-hand side r. -/
def Rim (a b c d e : k) (x : Fin 5 → k) (r : k) : Prop :=
  x 4 + a * x 0 + x 1 = r ∧
  x 0 + b * x 1 + x 2 = r ∧
  x 1 + c * x 2 + x 3 = r ∧
  x 2 + d * x 3 + x 4 = r ∧
  x 3 + e * x 4 + x 0 = r

def Kernel (a b c d e : k) (x : Fin 5 → k) : Prop :=
  Rim a b c d e x 0 ∧ x 0 + x 1 + x 2 + x 3 + x 4 = 0

def edge (x y : Fin 5 → k) : k := x 0 * y 1 - x 1 * y 0

/-- Eliminate the last three entries using rows zero and one and
the hub equation. The remaining rows constrain the first two. -/
theorem eliminate {x : Fin 5 → k} (hx : Kernel a b c d e x) :
    ((a-c) * x 0 + (1+b-b*c) * x 1 = 0) ∧
    ((a*d-a-1) * x 0 + (b*d-b-1) * x 1 = 0) ∧
    ((1+a-a*e) * x 0 + (b-e) * x 1 = 0) := by
  obtain ⟨⟨h₀, h₁, h₂, h₃, h₄⟩, hs⟩ := hx
  have h : x 3 - a * x 0 - b * x 1 = 0 := by
    linear_combination hs - h₀ - h₁
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h₂ - c * h₁ - h
  · linear_combination h₃ - h₁ - h₀ - d * h
  · linear_combination h₄ - e * h₀ - h

theorem edge_coefficients {x y : Fin 5 → k} {u v : k}
    (h : edge x y ≠ 0)
    (hx : u * x 0 + v * x 1 = 0) (hy : u * y 0 + v * y 1 = 0) :
    u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show u * edge x y = 0 by
      unfold edge
      linear_combination y 1 * hx - x 1 * hy)).resolve_right h
  · apply (mul_eq_zero.mp (show v * edge x y = 0 by
      unfold edge
      linear_combination x 0 * hy - y 0 * hx)).resolve_right h

/-- Only the determinant of the first edge needs to be nonzero. -/
theorem constant_diagonal {x y : Fin 5 → k}
    (hx : Kernel a b c d e x) (hy : Kernel a b c d e y)
    (h : edge x y ≠ 0) :
    b = a ∧ c = a ∧ d = a ∧ e = a ∧ a ^ 2 - a - 1 = 0 := by
  obtain ⟨x₂, x₃, x₄⟩ := eliminate hx
  obtain ⟨y₂, y₃, y₄⟩ := eliminate hy
  obtain ⟨hac, hbc⟩ := edge_coefficients h x₂ y₂
  obtain ⟨had, _⟩ := edge_coefficients h x₃ y₃
  obtain ⟨hae, hbe⟩ := edge_coefficients h x₄ y₄
  have hca : c = a := (sub_eq_zero.mp hac).symm
  have heb : e = b := (sub_eq_zero.mp hbe).symm
  subst c
  subst e
  have hba : b = a := by linear_combination hbc - hae
  subst b
  have ha : a ≠ 0 := by
    intro hzero
    simp [hzero] at hae
  have hda : d = a := by
    apply mul_left_cancel₀ ha
    linear_combination had + hae
  exact ⟨rfl, rfl, hda, rfl, by linear_combination -hae⟩

/-- The two kernel vectors have their first coordinates in the
standard basis. The third vector solves the equation for the hub. -/
theorem root_vectors (h : d ^ 2 - d - 1 = 0) :
    Kernel d d d d d ![1, 0, -1, d, -d] ∧
    Kernel d d d d d ![0, 1, -d, d, -1] ∧
    edge ![1, 0, -1, d, -d] ![0, 1, -d, d, -1] = 1 ∧
    Rim d d d d d ![0, 0, 1, 1-d, 1] 1 := by
  simp [Kernel, Rim, edge]
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination h | linear_combination -h

theorem unit_criterion :
    (∃ (a b c d e : k) (x y w : Fin 5 → k), Kernel a b c d e x ∧
      Kernel a b c d e y ∧ edge x y ≠ 0 ∧ Rim a b c d e w 1) ↔
    ∃ t : k, t ^ 2 - t - 1 = 0 := by
  constructor
  · rintro ⟨a, b, c, d, e, x, y, w, hx, hy, h, _⟩
    exact ⟨a, (constant_diagonal hx hy h).2.2.2.2⟩
  · rintro ⟨t, ht⟩
    obtain ⟨hx, hy, h, hw⟩ := root_vectors ht
    exact ⟨t, t, t, t, t, _, _, _, hx, hy, h.symm ▸ one_ne_zero, hw⟩

end Unit

section Weighted
variable {R : Type*} [CommRing R]

/-- At one rim vertex, let a and b be the incident weights. If the
previous weighted determinant is one, the row equations for both
vectors have a common diagonal entry exactly when the next weighted
determinant is also one. The proof gives the entry explicitly. -/
theorem weighted_row (a b x₀ y₀ x₁ y₁ x₂ y₂ : R)
    (hl : a * (x₀*y₁ - y₀*x₁) = 1) :
    (∃ d : R, a*x₀ + d*x₁ + b*x₂ = 0 ∧ a*y₀ + d*y₁ + b*y₂ = 0) ↔
      b * (x₁*y₂ - y₁*x₂) = 1 := by
  constructor
  · rintro ⟨d, hx, hy⟩
    linear_combination hl - y₁ * hx + x₁ * hy
  · intro hr
    refine ⟨-a*b*(x₀*y₂ - y₀*x₂), ?_, ?_⟩
    · linear_combination -(a*x₀) * hr - (b*x₂) * hl
    · linear_combination -(a*y₀) * hr - (b*y₂) * hl

/-- Use the first edge as the standard basis. The last three vectors
are (x,t), (y,u), (z,v). The five consecutive determinants are
1, 1, -q, p-1-q, 1, and the vectors have zero sum. -/
def Normalized (p q x t y u z v : R) : Prop :=
  -x = 1 ∧ x*u - t*y = -q ∧ y*v - u*z = p-1-q ∧ -v = 1 ∧
  1+x+y+z = 0 ∧ 1+t+u+v = 0

/-- The determinant and sum equations recover the other coordinates
uniquely from t and cut out the given monic quadratic. -/
theorem normalized_iff (p q x t y u z v : R) :
    Normalized p q x t y u z v ↔
      x = -1 ∧ y = 1-p-t ∧ u = -t ∧ z = p+t-1 ∧ v = -1 ∧
      t^2 + p*t + q = 0 := by
  constructor
  · rintro ⟨hx, h₂, h₃, hv, hs, ht⟩
    have hx' : x = -1 := by linear_combination -hx
    have hv' : v = -1 := by linear_combination -hv
    have hz : z = -y := by linear_combination hs + hx
    have hu : u = -t := by linear_combination ht + hv
    subst x
    subst v
    subst z
    subst u
    have hy : y = 1-p-t := by linear_combination h₂ - h₃
    subst y
    exact ⟨rfl, rfl, rfl, by ring, rfl, by linear_combination h₂⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, h⟩
    unfold Normalized
    refine ⟨by ring, ?_, ?_, by ring, by ring, by ring⟩
    · linear_combination h
    · linear_combination h

theorem weighted_criterion (p q : R) :
    (∃ x t y u z v, Normalized p q x t y u z v) ↔
    ∃ t : R, t^2 + p*t + q = 0 := by
  constructor
  · rintro ⟨x, t, y, u, z, v, h⟩
    exact ⟨t, ((normalized_iff ..).mp h).2.2.2.2.2⟩
  · rintro ⟨t, h⟩
    exact ⟨-1, t, 1-p-t, -t, p+t-1, -1,
      (normalized_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl, h⟩⟩

end Weighted
end Wheel20
