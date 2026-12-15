import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The rank-two choice and coefficient extraction, including characteristic two.
The norm calculation only requires the ring of first jets. -/
namespace Critical23

variable {K : Type*} [Field K]

theorem cycle (x y u v : K) :
    (x*u = 0 ∧ y*v = 0 ∧ x+v = 1 ∧ y+u = 1) ↔
    (u = 0 ∨ u = 1) ∧ x = 1-u ∧ y = 1-u ∧ v = u := by
  constructor
  · rintro ⟨h, j, a, b⟩
    have vu : v = u := by
      linear_combination j - h + u * a - v * b
    subst v
    have xu : x = 1-u := by linear_combination a
    have yu : y = 1-u := by linear_combination b
    refine ⟨?_, xu, yu, rfl⟩
    rw [xu, mul_eq_zero] at h
    exact h.symm.imp_right (fun e => (sub_eq_zero.mp e).symm)
  · rintro ⟨h, rfl, rfl, rfl⟩
    rcases h with e | e <;> simp [e]

theorem simple (u : K) (h : u = 0 ∨ u = 1) : (1 - 2*u)^2 = 1 := by
  rcases h with rfl | rfl <;> ring

section Jets
variable {R : Type*} [CommRing R]

def productJet : List R → R × R
  | [] => (1,0)
  | a :: L => ((productJet L).1, (productJet L).2 - a * (productJet L).1)

/-- The constant and linear coefficients of the product of the factors 1-ta.
Repeated answers are counted with multiplicity. -/
theorem first_sum (L : List R) : productJet L = (1, -L.sum) := by
  induction L with
  | nil => simp [productJet]
  | cons a L ih =>
    simp only [productJet, ih, List.sum_cons, Prod.mk.injEq, true_and]
    ring

end Jets
end Critical23
