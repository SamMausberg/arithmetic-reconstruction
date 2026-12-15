import Arithmetic.Foundations.Coordinates.Visibility20
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter

/-!
# Recovering multiplicities from ranks on nilpotent blocks

The input is a nonnegative integer n and a multiset s of orders. In the
Smith calculation n counts the units and the remaining orders are positive.
A block of size j contributes j for a unit and max(j-a,0) for an order a.
Starting with that rule, we prove that reflected pairs of block sizes carry
exactly the information in a longer initial segment of the rank sequence.

The passage from matrices to this numerical rule, and the realization of
the reflected pairs by substitutions over the dual numbers, are separate
linear algebra arguments in the paper.
-/

namespace JetRanks20
open Multiset

def rank (n : ℕ) (s : Multiset ℕ) (j : ℕ) : ℕ :=
  j * n + (s.map (fun a => j - a)).sum

variable {n d h j p : ℕ} {s t : Multiset ℕ}

theorem rank_zero (n : ℕ) (s : Multiset ℕ) : rank n s 0 = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [rank]
  | cons a s ih =>
    simp only [rank, map_cons, sum_cons, Nat.zero_sub, zero_add] at ih ⊢
    exact ih

theorem rank_cons (n j a : ℕ) (s : Multiset ℕ) :
    rank n (a ::ₘ s) j = rank n s j + (j - a) := by
  simp only [rank, map_cons, sum_cons]
  omega

theorem rank_one (n : ℕ) (s : Multiset ℕ) : rank n s 1 = n + s.count 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [rank]
  | cons a s ih =>
    rw [rank_cons, ih, count_cons]
    split <;> omega

/-- Nonnegative form of the second difference identity. -/
theorem curvature (n : ℕ) (s : Multiset ℕ) (hj : 1 ≤ j) :
    rank n s (j+1) + rank n s (j-1) = 2 * rank n s j + s.count j := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [rank, map_zero, sum_zero, add_zero, count_zero]
    have hmul : (j-1) * n + n = j * n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
    rw [Nat.succ_mul]
    omega
  | cons a s ih =>
    rw [rank_cons, rank_cons, rank_cons, count_cons]
    split <;> omega

theorem multiplicity (n : ℕ) (s : Multiset ℕ) (hj : 1 ≤ j) :
    s.count j = rank n s (j+1) + rank n s (j-1) - 2 * rank n s j := by
  rw [curvature n s hj, Nat.add_sub_cancel_left]

/-- The last observable order is one less than the largest block size.
We allow zero in the multiset here, with n fixed on both sides. -/
theorem ranks_iff_counts (n p : ℕ) (s t : Multiset ℕ) :
    (∀ j ≤ p, rank n s j = rank n t j) ↔
      ∀ a < p, s.count a = t.count a := by
  constructor
  · intro he a ha
    by_cases hz : a = 0
    · subst a
      have h₁ := he 1 ha
      rw [rank_one, rank_one] at h₁
      exact Nat.add_left_cancel h₁
    · have hpos : 1 ≤ a := by omega
      rw [multiplicity n s hpos, multiplicity n t hpos,
          he (a+1) ha, he (a-1) (by omega), he a ha.le]
  · intro hc j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => rw [rank_zero, rank_zero]
      | 1 => rw [rank_one, rank_one, hc 0 (by omega)]
      | a+2 =>
        have hs := curvature n s (show 1 ≤ a+1 by omega)
        have ht := curvature n t (show 1 ≤ a+1 by omega)
        rw [hc (a+1) hj, ih (a+1) (by omega) (by omega),
            ih (a+1-1) (by omega) (by omega)] at hs
        exact Nat.add_right_cancel (hs.trans ht.symm)

/-- Compare the ranks on single blocks through d and on size pairs
(d+j,d-j) through distance h. A size zero block contributes zero. -/
def SameData (n d h : ℕ) (s t : Multiset ℕ) : Prop :=
  (∀ i ≤ d, rank n s i = rank n t i) ∧
  (∀ j, 1 ≤ j → j ≤ h →
    rank n s (d+j) + rank n s (d-j) = rank n t (d+j) + rank n t (d-j))

/-- Cancelling the known smaller block recovers one new rank per distance. -/
theorem reflection_iff (n d h : ℕ) (s t : Multiset ℕ) :
    SameData n d h s t ↔ ∀ i ≤ d + h, rank n s i = rank n t i := by
  constructor
  · rintro ⟨base, reflected⟩ i hi
    by_cases hd : i ≤ d
    · exact base i hd
    · have hr := reflected (i-d) (by omega) (by omega)
      rw [Nat.add_sub_of_le (by omega : d ≤ i), base _ (Nat.sub_le _ _)] at hr
      exact Nat.add_right_cancel hr
  · intro ranks
    refine ⟨fun i hi => ranks i (by omega), ?_⟩
    intro j _ hj
    rw [ranks (d+j) (by omega), ranks (d-j) (by omega)]

theorem reflected_counts (n d h : ℕ) (s t : Multiset ℕ) :
    SameData n d h s t ↔ ∀ a < d + h, s.count a = t.count a :=
  (reflection_iff n d h s t).trans (ranks_iff_counts n (d+h) s t)

/-- At full distance d, the observed orders are 1 through 2d-1. -/
theorem dual_counts (n d : ℕ) (hs : 0 ∉ s) (ht : 0 ∉ t) :
    SameData n d d s t ↔ ∀ a, 1 ≤ a → a < 2*d → s.count a = t.count a := by
  rw [reflected_counts]
  constructor
  · intro h a _ ha
    exact h a (by omega)
  · intro h a ha
    by_cases hz : a = 0
    · rw [hz, count_eq_zero.mpr hs, count_eq_zero.mpr ht]
    · exact h a (by omega) (by omega)

/-- The contribution of a direct sum is the sum over its block sizes. -/
def total (n : ℕ) (s : Multiset ℕ) (blocks : Multiset ℕ) : ℕ :=
  (blocks.map (rank n s)).sum

theorem totals_iff (n p : ℕ) (s t : Multiset ℕ) :
    (∀ b : Multiset ℕ, (∀ j ∈ b, j ≤ p) → total n s b = total n t b) ↔
      ∀ j ≤ p, rank n s j = rank n t j := by
  constructor
  · intro h j hj
    have hsingle := h {j} (by simpa using hj)
    simpa only [total, map_singleton, sum_singleton] using hsingle
  · intro h b hb
    unfold total
    rw [Multiset.map_congr rfl (fun j hj => h j (hb j hj))]

/-- No additive probe with every block of size at most 2d can distinguish
a pair of lists missed by the indicated single and reflected probes. -/
theorem all_bounded_blocks (n d : ℕ) (s t : Multiset ℕ) :
    SameData n d d s t ↔
      ∀ b : Multiset ℕ, (∀ j ∈ b, j ≤ 2*d) → total n s b = total n t b := by
  rw [reflection_iff, totals_iff, show 2*d = d+d by omega]

/-- The first discrepancy of multiplicities is visible exactly when the
largest recoverable size strictly exceeds its order. -/
theorem first_difference (n d h : ℕ)
    (before : ∀ a < j, s.count a = t.count a) (atOrder : s.count j ≠ t.count j) :
    SameData n d h s t ↔ d + h ≤ j := by
  rw [reflected_counts]
  constructor
  · intro same
    exact le_of_not_gt fun hlt => atOrder (same j hlt)
  · intro hle a ha
    exact before a (lt_of_lt_of_le ha hle)

/-- Equivalently, d = floor(j/2)+1 is the first distinguishing size
for the reflected data at full distance. -/
theorem first_dual_size (n d : ℕ)
    (before : ∀ a < j, s.count a = t.count a) (atOrder : s.count j ≠ t.count j) :
    ¬ SameData n d d s t ↔ j / 2 + 1 ≤ d := by
  rw [first_difference n d d before atOrder]
  omega

/-- At the first distinguishing block the rank difference is exactly the
multiplicity difference, expressed with cross sums in the natural numbers. -/
theorem first_jump (n : ℕ) (before : ∀ a < j, s.count a = t.count a) :
    rank n s (j+1) + t.count j = rank n t (j+1) + s.count j := by
  by_cases hz : j = 0
  · subst j
    rw [rank_one, rank_one]
    omega
  · have same := (ranks_iff_counts n j s t).mpr before
    have hs := curvature n s (show 1 ≤ j by omega)
    have ht := curvature n t (show 1 ≤ j by omega)
    rw [same _ (Nat.sub_le _ _), same _ (le_refl j)] at hs
    omega

/-- Adding any orders at or beyond the recovered block length is invisible.
A single new entry at the boundary witnesses sharpness. -/
theorem invisible_add (n d h : ℕ) (s t : Multiset ℕ) :
    SameData n d h s (s + t) ↔ ∀ a ∈ t, d + h ≤ a := by
  rw [reflected_counts]
  constructor
  · intro same a ha
    by_contra hlt
    have e := same a (lt_of_not_ge hlt)
    rw [count_add] at e
    exact (count_eq_zero.mp (by omega : t.count a = 0)) ha
  · intro hle a hlt
    have absent : a ∉ t := fun ha => hlt.not_ge (hle a ha)
    rw [count_add, count_eq_zero.mpr absent, add_zero]

open Visibility20

/-- Once p reaches every order, three times the excess rank plus the
weight is independent of the distribution of the orders. -/
theorem rank_weight (n b : ℕ) (hb : 1 ≤ b) (h : ∀ a ∈ s, b ≤ a ∧ a ≤ p) :
    3 * (rank n s p - p * n) + weight s =
      3 * (s.card * (p - b)) + s.card * (3 * b - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [rank, weight]
  | cons a s ih =>
    have ha := h a (mem_cons_self _ _)
    have hh := ih fun c hmem => h c (mem_cons_of_mem hmem)
    simp only [rank, weight, map_cons, sum_cons, card_cons, Nat.succ_mul] at hh ⊢
    omega

/-- A single rank recovers storage redundancy even when orders of one
are present and no coordinate factorization is possible. -/
theorem storage_single_rank (pos : ∀ a ∈ s, 1 ≤ a) (budget : weight s ≤ n)
    (hp : 2 ≤ p) (hlarge : (n+1)/3 < p) :
    (rank n s p - p * n + (p - 2)) / (p - 1) = s.card := by
  have h := rank_weight (s := s) n 1 (p := p) (by decide) (by
    intro a ha
    have hcost := (entry_lb ha).trans budget
    exact ⟨pos a ha, by omega⟩)
  have lower : s.card * 2 ≤ weight s := weight_lb pos
  apply Nat.div_eq_of_lt_le
  · by_cases hz : s.card = 0
    · rw [hz, Nat.zero_mul]
      exact Nat.zero_le _
    · omega
  · rw [Nat.succ_mul]
    omega

/-- A single rank determines the whole excess. For p above the uniform
order bound the ranges for distinct cardinalities are disjoint. -/
theorem single_rank (hs : Fits n s) (hp : 3 ≤ p) (hlarge : (n+1)/3 < p) :
    (rank n s p - p * n + (p - 3)) / (p - 2) = s.card := by
  have h := rank_weight (s := s) n 2 (p := p) (by decide)
    (fun a ha => ⟨hs.1 a ha, (order_bound hs ha).trans hlarge.le⟩)
  have lower : s.card * 5 ≤ weight s := weight_lb hs.1
  have upper := hs.2
  apply Nat.div_eq_of_lt_le
  · by_cases hz : s.card = 0
    · rw [hz, Nat.zero_mul]
      exact Nat.zero_le _
    · omega
  · rw [Nat.succ_mul]
    omega

/-- A single reflected probe at the endpoint has size d and contributes
the rank at 2d. This d suffices as soon as 2d exceeds the last order. -/
theorem single_dual_rank (hs : Fits n s) (hd : 2 ≤ d)
    (hlarge : (n+1)/3 < 2*d) :
    (rank n s (d+d) + rank n s (d-d) - (2*d) * n + (2*d - 3)) / (2*d - 2) =
      s.card := by
  rw [Nat.sub_self, rank_zero, add_zero, show d+d = 2*d by omega]
  exact single_rank hs (by omega) hlarge

/-- One endpoint probe suffices at full distance, including order one. -/
theorem storage_dual_rank (pos : ∀ a ∈ s, 1 ≤ a) (budget : weight s ≤ n)
    (hd : 1 ≤ d) (hlarge : (n+1)/3 < 2*d) :
    (rank n s (d+d) + rank n s (d-d) - (2*d) * n + (2*d - 2)) / (2*d - 1) =
      s.card := by
  rw [Nat.sub_self, rank_zero, add_zero, show d+d = 2*d by omega]
  exact storage_single_rank pos budget (by omega) hlarge

/-- The size cutoff is necessary even when all smaller ranks are supplied.
The empty list and a single maximal order give different excesses. -/
theorem below_cutoff (hn : 5 ≤ n) (hp : p ≤ (n+1)/3) :
    ∃ s t : Multiset ℕ, Fits n s ∧ Fits n t ∧ s.card ≠ t.card ∧
      ∀ j ≤ p, rank n s j = rank n t j := by
  let a := (n+1)/3
  have ha : 2 ≤ a := by unfold a; omega
  have hw : weight {a} ≤ n := by
    simp only [weight, map_singleton, sum_singleton]
    unfold a
    omega
  refine ⟨0, {a}, by simp [Fits, weight], ⟨?_, hw⟩, by simp, ?_⟩
  · simpa using ha
  · intro j hj
    have hzero : j - a = 0 := Nat.sub_eq_zero_of_le (hj.trans hp)
    simp [rank, hzero]

end JetRanks20
