import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flow between pairs of Harder--Narasimhan factors

The finite calculation in the joint proof in Section 13. The arithmetic
input is the balance at each cell. The three differences of degrees in
the paper supply its nonnegative flows. Empty cells are permitted.
-/

namespace Kernel15
open Finset

variable {C I E : Type*} [Fintype C] [DecidableEq C] [Fintype I] [Fintype E]

theorem weightedSum (owner : I → C) (x : I → ℝ) (s : C → ℝ) :
    ∑ c, s c * ∑ i with owner i = c, x i = ∑ i, s (owner i) * x i := by
  rw [← sum_fiberwise univ owner (fun i => s (owner i) * x i)]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

variable (cell : I → C) (src dst : E → C) (flow : E → ℝ)
  (v : C → ℝ) (w : I → ℝ)

/-- The cell totals of the deviations equal the incoming flow less
the outgoing flow. No assumption is made about cells of height zero. -/
def Balanced : Prop := ∀ c,
  (∑ i with cell i = c, (w i - v (cell i))) =
  (∑ e with dst e = c, flow e) - (∑ e with src e = c, flow e)

variable (balance : Balanced cell src dst flow v w)

include balance in
theorem summation (s : C → ℝ) :
    (∑ i, s (cell i) * (w i - v (cell i))) =
     ∑ e, (s (dst e) - s (src e)) * flow e := by
  rw [← weightedSum cell (fun i => w i - v (cell i)) s]
  unfold Balanced at balance
  simp only [balance]
  simp only [mul_sub, sum_sub_distrib, sub_mul]
  rw [weightedSum dst flow, weightedSum src flow]

include balance in
/-- Exact loss for an arbitrary cost and an arbitrary choice of slopes. -/
theorem cost (f : ℝ → ℝ) (s : C → ℝ) :
    (∑ i, f (w i)) - (∑ i, f (v (cell i))) =
    (∑ i, (f (w i) - f (v (cell i)) - s (cell i) * (w i - v (cell i)))) +
    ∑ e, (s (dst e) - s (src e)) * flow e := by
  rw [sum_sub_distrib, sum_sub_distrib, summation cell src dst flow v w balance s]
  ring

include balance in
theorem supported (f : ℝ → ℝ) (s : C → ℝ)
    (hf : ∀ i, s (cell i) * (w i - v (cell i)) ≤ f (w i) - f (v (cell i)))
    (hs : ∀ e, s (src e) ≤ s (dst e)) (hflow : ∀ e, 0 ≤ flow e) :
    (∑ i, f (v (cell i))) ≤ ∑ i, f (w i) := by
  rw [← sub_nonneg, cost cell src dst flow v w balance f s]
  exact add_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (hf i))
    (sum_nonneg fun e _ => mul_nonneg (sub_nonneg.mpr (hs e)) (hflow e))

include balance in
theorem squares :
    (∑ i, w i ^ 2) - (∑ i, v (cell i) ^ 2) =
    (∑ i, (w i - v (cell i)) ^ 2) + 2 * ∑ e, (v (dst e) - v (src e)) * flow e := by
  rw [cost cell src dst flow v w balance (fun x => x ^ 2) (fun c => 2 * v c), mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun e _ => by ring


end Kernel15
