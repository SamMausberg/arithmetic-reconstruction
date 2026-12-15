import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The loss of middle indices in a product

If the two sets of available entries have different shapes, count
the missing entries by the middle index of multiplication.
-/
namespace Fibres22

open Finset
variable {d : ℕ} (left right : Fin d → ℕ)

def good (a : ℕ) : Finset (Fin d) :=
  univ.filter fun j => a ≤ left j ∧ a ≤ right j

theorem cost (m : ℕ)
    (stop : (good left right (m+1)).card ≤ m) :
    (d - m)^2 ≤ ∑ j, ((d - left j) + (d - right j)) := by
  let B := univ \ good left right (m+1)
  have length : d - m ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left stop _
  have pay : ∀ j ∈ B, d - m ≤ (d - left j) + (d - right j) := by
    intro j hj
    have h := (mem_sdiff.mp hj).2
    simp [good] at h
    omega
  calc
    _ = (d - m) * (d - m) := sq _
    _ ≤ B.card * (d - m) := Nat.mul_le_mul_right _ length
    _ = ∑ _j ∈ B, (d - m) := by simp
    _ ≤ ∑ j ∈ B, ((d - left j) + (d - right j)) := sum_le_sum pay
    _ ≤ _ := sum_le_sum_of_subset (subset_univ B)

theorem choose_size :
    ∃ m ≤ d, m ≤ (good left right m).card ∧
      (d - m)^2 ≤ ∑ j, ((d - left j) + (d - right j)) := by
  let sizes := (range (d+1)).filter fun a => a ≤ (good left right a).card
  have ne : sizes.Nonempty := ⟨0, by simp [sizes]⟩
  let m := sizes.max' ne
  have hm := mem_filter.mp (max'_mem sizes ne)
  have upper : m ≤ d := Nat.le_of_lt_succ (mem_range.mp hm.1)
  refine ⟨m,upper,hm.2,cost left right m ?_⟩
  by_contra! h
  have le : (good left right (m+1)).card ≤ d := by
    simpa using card_le_univ (good left right (m+1))
  have big : m+1 ∈ sizes := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  exact Nat.not_succ_le_self m (le_max' sizes (m+1) big)

end Fibres22
