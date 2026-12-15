import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two counts on cubes. The first concerns normalized masses after conditioning
on a lower ideal. The second sums a local estimate on four-flats. The
combinatorial identification of the types of four-flats is in the paper.
-/

open Finset
namespace Incidence15

section Probability
variable {x : ℝ}

/-- In the cylinder with all the other coordinates fixed to success, the
full intersection has received an extra multiplier. -/
theorem three_failures (a b c d : ℝ) :
    a*b*c - (a*b+a*c+b*c) + (a+b+c) - d =
      (a-1)*(b-1)*(c-1) - (d-1) := by ring

/-- Remove one level of excess and one level on a thickest branch.
The same inequality balances two branches at fixed total.
Use the cross-multiplied comparison, so no divisions are needed. -/
theorem remove_level (h : 1 ≤ x) {a b : ℕ} (le : b ≤ a) :
    (x^(a+1)-1)*(x^b-1) ≤ (x^a-1)*(x^(b+1)-1) := by
  rw [pow_succ, pow_succ]
  have e := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (pow_le_pow_right₀ h le))
  linarith

/-- The exact range for a three-branch presentation at excess one. -/
theorem signs (a b c : ℝ) (hx : 1 < x) (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) :
    (0 ≤ 1+(x-1) ∧ 0 ≤ a-x ∧ 0 ≤ b-x ∧ 0 ≤ c-x ∧
     0 ≤ (a-1)*(b-1)+(x-1) ∧ 0 ≤ (a-1)*(c-1)+(x-1) ∧
     0 ≤ (b-1)*(c-1)+(x-1) ∧
     0 ≤ a*b*c - (a*b+a*c+b*c) + (a+b+c) - x) ↔
    x-1 ≤ (a-1)*(b-1)*(c-1) := by
  rw [three_failures, sub_nonneg (b := x - 1)]
  have ax : 0 ≤ a-1 := by linarith
  have bx : 0 ≤ b-1 := by linarith
  have cx : 0 ≤ c-1 := by linarith
  have dx : 0 ≤ x-1 := by linarith
  simp only [add_nonneg zero_le_one dx, sub_nonneg.mpr ha, sub_nonneg.mpr hb,
    sub_nonneg.mpr hc, add_nonneg (mul_nonneg ax bx) dx, add_nonneg (mul_nonneg ax cx) dx,
    add_nonneg (mul_nonneg bx cx) dx, true_and]

end Probability

section Four

variable {N R : ℝ}

/-- The local table. First count all eight parallel pairs, then the fifteen
hyperplanes at their centre, then the seven through a different point. -/
inductive Row : ℝ → ℝ → ℝ → Prop
  | empty : Row 0 0 0
  | pairs : Row 8 8 10
  | centre : Row 15 0 15
  | other : Row 7 8 9

theorem slack (h : 10 < N) (r : 8*R = N-8) {i o w : ℝ} (t : Row i o w) :
    9*(i + R*o) ≤ (N-1)*w ∧
    (9*(i + R*o) = (N-1)*w ↔ w = 0 ∨ w = 9) := by
  cases t <;> constructor
  all_goals first | linarith | (constructor <;> intro e <;> first | (left; rfl) | (right; rfl) | linarith | rcases e with a|a <;> linarith)

/-- Sum the incidence bound without assuming that the point distribution
has full support. Equality restricts all rows meeting a positive point. -/
theorem lower_bound {X T : Type*} [Fintype X] [Fintype T]
    (μ : X → ℝ) (prob : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (i o w : X → T → ℝ)
    (types : ∀ x t, Row (i x t) (o x t) (w x t))
    (h : 10 < N) (r : 8*R = N-8)
    (A F : ℝ) (rc : 0 < R*A)
    (count : ∀ x, ∑ t, (i x t + R*o x t) = R*A)
    (upper : ∑ x, μ x * ∑ t, w x t ≤ 4 * (R*A) * F) :
    9 ≤ 4 * (N-1) * F ∧
     (9 = 4 * (N-1) * F → ∀ x, 0 < μ x → ∀ t, w x t = 0 ∨ w x t = 9) := by
  let gap := fun x t => (N-1)*w x t - 9*(i x t + R*o x t)
  have gn : ∀ x t, 0 ≤ gap x t :=
    fun x t => sub_nonneg.mpr (slack h r (types x t)).1
  have m : (∑ x, μ x * ∑ t, gap x t) =
      (N-1) * (∑ x, μ x * ∑ t, w x t) - 9 * (R*A) := by
    simp only [gap, sum_sub_distrib, ← mul_sum, count, mul_sub]
    rw [← sum_mul, mass, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have non : ∀ x ∈ (univ : Finset X), 0 ≤ μ x * ∑ t, gap x t :=
    fun x _ => mul_nonneg (prob x) (sum_nonneg (fun t _ => gn x t))
  have hi := mul_le_mul_of_nonneg_left upper (show 0 ≤ N-1 by linarith)
  constructor
  · apply le_of_mul_le_mul_left _ rc
    linarith [sum_nonneg non]
  · intro e x hx t
    have z : (∑ x, μ x * ∑ t, gap x t) = 0 := by
      linarith [sum_nonneg non, congrArg (fun z => R*A*z) e]
    have z₁ := (sum_eq_zero_iff_of_nonneg non).mp z x (mem_univ _)
    have z₂ := (mul_eq_zero.mp z₁).resolve_left hx.ne'
    have z₃ := (sum_eq_zero_iff_of_nonneg (fun u _ => gn x u)).mp z₂ t (mem_univ _)
    exact (slack h r (types x t)).2.mp (sub_eq_zero.mp z₃).symm

end Four
end Incidence15
