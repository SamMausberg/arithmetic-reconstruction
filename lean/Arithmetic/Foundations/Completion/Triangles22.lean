import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

/-!
# Equations for matrix rigidity

The three weights used at each of the two scales. The last lemma is
the nonsingularity calculation for one triangle, in any characteristic.
-/
namespace Triangles22

def ab (i j : ℤ) := i^2 - 4*i*j + 2*j^2
def bc (j k : ℤ) := 2*j^2 - 4*j*k + k^2
def ca (k i : ℤ) := 2*k*i

theorem weight (i j k : ℤ) :
    ab i j + bc j k + ca k i = (i - 2*j + k)^2 := by
  unfold ab bc ca
  ring

theorem least (i j k : ℤ) : 0 ≤ ab i j + bc j k + ca k i := by
  rw [weight]
  exact sq_nonneg _

theorem active (i j k : ℤ) :
    ab i j + bc j k + ca k i = 0 ↔ i + k = 2*j := by
  rw [weight, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

theorem cycle {K : Type*} [Field K] {x y a b c : K}
    (sep : x^3 ≠ y^3)
    (f : x*b = y*a) (g : x*c = y*b) (h : x*a = y*c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have first : ∀ u v w : K, x*v = y*u → x*w = y*v → x*u = y*w → u = 0 := by
    intro u v w e₁ e₂ e₃
    have zero : (x^3-y^3)*u = 0 := calc
      _ = x^2*(x*u-y*w) + x*y*(x*w-y*v) + y^2*(x*v-y*u) := by ring
      _ = 0 := by rw [e₁,e₂,e₃]; ring
    exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr sep)
  exact ⟨first a b c f g h, first b c a g h f, first c a b h f g⟩
end Triangles22
