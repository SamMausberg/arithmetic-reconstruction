import Arithmetic.Foundations.Completion.Stars23

/-!
# Recovering a set function from expected losses

The same calculation applies to matroid ranks and lengths of projected
codes. There is no submodularity assumption in the inversion.
-/

namespace Stars23

variable {E : Type*} [DecidableEq E]

def loss (p : ℝ) (r : Objective E) (T A B : Edges E) :=
  toss p A (toss p B r) T - toss p (A ∪ B) r T

theorem loss_eq (p : ℝ) (r : Objective E) (T A B : Edges E) :
    loss p r T A B = p * (1-p) *
      (r (T ∪ A) + r (T ∪ B) - r T - r (T ∪ A ∪ B)) := by
  simp only [loss, toss, ← Finset.union_assoc]
  ring

/-- The loss is the drop in the marginal value of i when j is disclosed. -/
theorem singleton_loss (p : ℝ) (r : Objective E) (T : Edges E) (i j : E) :
    loss p r T {i} {j} = p * (1-p) *
      ((r (insert i T) - r T) - (r (insert i (insert j T)) - r (insert j T))) := by
  rw [loss_eq]
  simp only [Finset.union_singleton, Finset.insert_comm j i]
  ring

variable {p : ℝ} {r s : Objective E}

/-- Even the singleton values can be obtained by merging two trials
on the same element over the empty background. -/
theorem duplicate_loss (p : ℝ) (r : Objective E) (i : E) :
    loss p r ∅ {i} {i} = p * (1-p) * (r {i} - r ∅) := by
  simp [singleton_loss]

/-- The change in marginal value on disclosing one more element. -/
def dropAt (f : Objective E) (T : Edges E) (i j : E) :=
  (f (insert i T) - f T) - (f (insert i (insert j T)) - f (insert j T))

/-- An error η on each normalized loss accumulates once per unordered
pair. The formula uses the cardinal as a real number, including at zero. -/
theorem loss_stability (η : ℝ) (empty : r ∅ = s ∅) (single : ∀ i, r {i} = s {i})
    (err : ∀ (T : Edges E) (i j : E), i ∉ T → j ∉ T → i ≠ j →
      |dropAt r T i j - dropAt s T i j| ≤ η) (T : Edges E) :
    |r T - s T| ≤ T.card * ((T.card : ℝ) - 1) / 2 * η := by
  have marginal (i : E) (U : Edges E) (hi : i ∉ U) :
      |(r (insert i U) - r U) - (s (insert i U) - s U)| ≤ U.card * η := by
    induction U using Finset.induction_on with
    | empty => simp [empty, single]
    | @insert j U hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      have h := abs_le.mp (err U i j hi.2 hj hi.1)
      unfold dropAt at h
      have a := abs_le.mp (ih hi.2)
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      apply abs_le.mpr
      constructor <;> linarith
  induction T using Finset.induction_on with
  | empty => simp [empty]
  | @insert i U hi ih =>
    have h := abs_le.mp (marginal i U hi)
    have a := abs_le.mp ih
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply abs_le.mpr
    constructor <;> linarith

/-- With the empty set and singletons fixed, every value is determined by
the two-coin experiments with distinct elements outside the background. -/
theorem recovered_of_losses (hp : 0 < p) (hq : p < 1)
    (empty : r ∅ = s ∅) (single : ∀ i, r {i} = s {i})
    (same : ∀ (T : Edges E) (i j : E), i ∉ T → j ∉ T → i ≠ j →
      loss p r T {i} {j} = loss p s T {i} {j}) : r = s := by
  have pos := mul_pos hp (sub_pos.mpr hq)
  funext T
  have bound := loss_stability 0 empty single (fun U i j hi hj ne => by
    have h := same U i j hi hj ne
    rw [singleton_loss, singleton_loss] at h
    exact (abs_eq_zero.mpr (sub_eq_zero.mpr (mul_left_cancel₀ pos.ne' h))).le) T
  simpa [sub_eq_zero] using bound

/-- Cutting off the bottom of either monotone supermodular deficit
at an arbitrary threshold preserves the four-set inequality. -/
theorem positive_part (a b c d t : ℝ) (sum : b + c ≤ a + d)
    (ends : (a ≤ b ∧ a ≤ c) ∨ (d ≤ b ∧ d ≤ c)) :
    max (b-t) 0 + max (c-t) 0 ≤ max (a-t) 0 + max (d-t) 0 := by
  rcases ends with h | h <;> simp only [max_def] <;> split_ifs <;> linarith

end Stars23
