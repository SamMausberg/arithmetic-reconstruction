import Mathlib.Data.Fintype.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
# What can be learned by adding a second triple?

ED §6 writes excess as the largest entry of an additive integer sequence.
The comparison below needs only attainment and a cancelling context for
the second object. The cycle decomposition producing them is in the paper.
-/

namespace Profiles24

section Comparison

variable {X I : Type*} [Add X] (p : X → I → ℤ) (cost : X → ℤ)
variable (add : ∀ x z i, p (x + z) i = p x i + p z i)
variable (maximum : ∀ x, IsGreatest (Set.range (p x)) (cost x))
variable {x y w : X} (cancel : ∀ i, p w i = -p y i)

include add maximum cancel in
/-- The same context tests y against every possible x. -/
theorem largest_gap (x : X) :
    cost (y+w) = 0 ∧
    IsGreatest (Set.range (fun i => p x i - p y i)) (cost (x+w)) ∧
    IsGreatest (Set.range (fun z => cost (x+z) - cost (y+z))) (cost (x+w)) := by
  obtain ⟨i, hi⟩ := (maximum (y+w)).1
  have hy : cost (y+w) = 0 := by rw [← hi, add, cancel, add_neg_cancel]
  have diff : (fun j => p x j - p y j) = p (x+w) := by
    funext j
    rw [add, cancel, sub_eq_add_neg]
  refine ⟨hy, diff.symm ▸ maximum (x+w), ⟨w, ?_⟩, ?_⟩
  · simp [hy]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨j, hj⟩ := (maximum (x+z)).1
    have a := (maximum (y+z)).2 (Set.mem_range_self j)
    have b := (maximum (x+w)).2 (Set.mem_range_self j)
    rw [add] at a hj
    rw [add, cancel] at b
    change cost (x+z) - cost (y+z) ≤ cost (x+w)
    omega

include add maximum cancel in
/-- Feasibility after every addition detects pointwise comparison. -/
theorem all_tests (x : X) :
    (∀ z, cost (y+z) ≤ 0 → cost (x+z) ≤ 0) ↔ ∀ i, p x i ≤ p y i := by
  constructor
  · intro h i
    obtain ⟨hw, hm, _⟩ := largest_gap p cost add maximum cancel x
    exact sub_nonpos.mp ((hm.2 (Set.mem_range_self i)).trans (h w hw.le))
  · intro h z hz
    obtain ⟨i, hi⟩ := (maximum (x+z)).1
    have he := ((maximum (y+z)).2 (Set.mem_range_self i)).trans hz
    rw [← hi, add]
    rw [add] at he
    exact (add_le_add_right (h i) _).trans he

end Comparison

/-- Dimension outside the order-two part. Equality in the second
inequality is equivalent to equality in the first. -/
theorem stability (n b e : ℕ) (split : 5*b ≤ n) (bound : 8*e ≤ 8*b + (n-5*b)) :
    3*(n-5*b) ≤ 8*(n-5*e) ∧
    (3*(n-5*b) = 8*(n-5*e) ↔ 8*e = 8*b + (n-5*b)) := by
  omega

section Tests

variable {I Q : Type*}

/-- An isolated drop in the profile. -/
def dip (i : I) [DecidableEq I] (j : I) : ℤ := if j = i then -1 else 0

/-- On the run with the zero profile, distinguish each possible hidden dip.
No single threshold can serve two positions. Q indexes the questions on
that run, so the argument also covers an adaptive choice of thresholds. -/
theorem scan_lower_bound [DecidableEq I] [Fintype I] [Fintype Q]
    (v : Q → I → ℤ)
    (separates : ∀ i, ∃ q, (∀ j, dip i j ≤ v q j) ∧ ¬ (∀ j, 0 ≤ v q j)) :
    Fintype.card I ≤ Fintype.card Q := by
  choose ask yes no using separates
  apply Fintype.card_le_of_injective ask
  intro i j h
  by_contra ne
  apply no i
  intro t
  by_cases ht : t = i
  · rw [h]
    simpa [dip, ht, ne] using yes j t
  · simpa [dip, ht] using yes i t

end Tests
end Profiles24
