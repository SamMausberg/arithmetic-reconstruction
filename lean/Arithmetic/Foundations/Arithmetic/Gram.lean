import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace Gram

variable {k : Type*} [Field k]

theorem recover (c : k) (hc : c ≠ 0) (h2 : (2 : k) ≠ 0)
    (x y z : k) (h₁ : y + z = 0) (h₂ : x + c*z = 0)
    (h₃ : x + c*y = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : 2*x = 0 := by
    calc
      _ = (x + c*z) + (x + c*y) - c*(y+z) := by ring
      _ = 0 := by rw [h₁,h₂,h₃]; ring
  have tx : x = 0 := (mul_eq_zero.mp hx).resolve_left h2
  rw [tx, zero_add] at h₂ h₃
  exact ⟨tx,(mul_eq_zero.mp h₃).resolve_left hc,(mul_eq_zero.mp h₂).resolve_left hc⟩

theorem fixed_coordinates (σ : k →+* k) (c : k) (hc : c ≠ 0)
    (h2 : (2 : k) ≠ 0) (hσ : σ c = c) (x y z : k) :
    (σ (y+z) = y+z ∧ σ (x+c*z) = x+c*z ∧ σ (x+c*y) = x+c*y) ↔
    (σ x = x ∧ σ y = y ∧ σ z = z) := by
  simp only [map_add, map_mul, hσ]
  constructor
  · rintro ⟨a,b,d⟩
    have eq := recover c hc h2 (σ x - x) (σ y - y) (σ z - z)
      (by rw [show σ y - y + (σ z - z) = σ y + σ z - (y+z) by ring, a, sub_self])
      (by rw [show σ x - x + c*(σ z - z) = σ x + c*σ z - (x+c*z) by ring, b, sub_self])
      (by rw [show σ x - x + c*(σ y - y) = σ x + c*σ y - (x+c*y) by ring, d, sub_self])
    exact ⟨sub_eq_zero.mp eq.1,sub_eq_zero.mp eq.2.1,sub_eq_zero.mp eq.2.2⟩
  · rintro ⟨a,b,d⟩
    rw [a,b,d]
    exact ⟨rfl,rfl,rfl⟩

end Gram
