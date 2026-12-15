import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace Relative

/-- Coordinates after lifting the pivot columns in the local splitting lemma.
The second block of D admits a left inverse. -/
theorem splitPivot {P B C U : Type*} [Zero C] [Zero U]
    (F : P → B × C) (D : B × C → U) (chosen : B → P) (left : U → C)
    (pivot : ∀ b, F (chosen b) = (b, 0))
    (complex : ∀ x, D (F x) = 0)
    (recover : ∀ q, left (D q) = q.2) (zero : left 0 = 0)
    (q : B × C) : (∃ x, F x = q) ↔ D q = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact complex x
  · intro h
    have z : q.2 = 0 := by rw [← recover q, h, zero]
    exact ⟨chosen q.1, (pivot q.1).trans (by rw [← z])⟩

/-- Moving an operator between the two input positions. -/
theorem slide {V : Type*} (T : V → V → V) (c : V → V)
    (symm : ∀ x y, T x y = T y x)
    (intertwine : ∀ x y, c (T x y) = T (c x) y)
    (x y : V) : c (T x y) = T x (c y) := by
  rw [symm x y, intertwine, symm (c y) x]

/-- Two such operators commute on the output of every contracted tensor. -/
theorem centralize {V : Type*} (T : V → V → V) (c d : V → V)
    (symm : ∀ x y, T x y = T y x)
    (hc : ∀ x y, c (T x y) = T (c x) y)
    (hd : ∀ x y, d (T x y) = T (d x) y)
    (x y : V) : c (d (T x y)) = d (c (T x y)) := by
  rw [slide T d symm hd x y, hc, hc, slide T d symm hd]

/-- The two formal lift expressions in the three-factor identity agree. -/
theorem cancellation {G : Type*} [Group G] (h b : G) :
    (h*b, (h*b)⁻¹*h, h⁻¹) = (h*b, b⁻¹, h⁻¹) := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- Scheme equations on the b=1 chart of E[2], over every ring of
characteristic two. Subtraction is used to avoid characteristic-specific tactics. -/
theorem lengthThree {R : Type*} [CommRing R] (a c d : R) :
    (a-c^2 = 0 ∧ a*c = 0 ∧ a*d = 0 ∧ a*c+c*d = 0 ∧ d-c^2 = 0 ∧ c*d = 0)
      ↔ (a=c^2 ∧ d=c^2 ∧ c^3=0) := by
  constructor
  · rintro ⟨h,ac,_,_,k,_⟩
    have ha := sub_eq_zero.mp h
    exact ⟨ha, sub_eq_zero.mp k, by rw [pow_succ, ← ha, ac]⟩
  · rintro ⟨rfl,rfl,h⟩
    have e : c^2*c = 0 := by rw [← pow_succ, h]
    have f : c*c^2 = 0 := by rw [mul_comm, e]
    have j : c^2*c^2 = 0 := by rw [show c^2*c^2=c^3*c by ring, h, zero_mul]
    exact ⟨sub_self _, e, j, by rw [e, f, zero_add], sub_self _, f⟩

end Relative
