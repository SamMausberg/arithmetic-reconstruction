import Arithmetic.Bases.FinalRow.RotaFieldOdd
import Mathlib.Tactic.LinearCombination

/-!
# The off-diagonal rectangle equations in characteristic two

The off-diagonal entries of a matrix satisfying all rectangle relations
are sums of row and column potentials. In dimension five, with zero
diagonal, this allows a direct expression in terms of sums of the
opposite rows and columns.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

def Rectangle (C : Mat K) : Prop :=
  ∀ i k j l, i ≠ j → i ≠ l → k ≠ j → k ≠ l → C i j + C k l = C i l + C k j

def rowSum (C : Mat K) (i : Idx) := ∑ j, C i j
def colSum (C : Mat K) (i : Idx) := ∑ j, C j i

theorem avoid_three (i j k : Idx) : ∃ l : Idx, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  revert i j k
  decide +kernel

theorem Rectangle.decompose {C : Mat K} (h : Rectangle C) :
    ∃ L M : Vec K, ∀ i j, i ≠ j → C i j = L i + M j := by
  let M : Vec K := fun j ↦ if j = 0 then C 1 0 - C 1 2 + C 0 2 else C 0 j
  have hr (i : Idx) : ∃ x : K, ∀ j, i ≠ j → C i j = x + M j := by
    by_cases hi : i = 0
    · subst i
      exact ⟨0, fun j hj ↦ by simp [M, hj.symm]⟩
    obtain ⟨k, hk, hk0, hk1⟩ := avoid_three i 0 1
    refine ⟨C i k - C 0 k, ?_⟩
    intro j hij
    by_cases hj : j = 0
    · subst j
      simp only [M, if_pos rfl]
      have h₁ := h i 1 0 k hi hk.symm (by decide) hk1.symm
      have h₂ := h 1 0 k 2 hk1.symm (by decide) hk0.symm (by decide)
      linear_combination h₁ - h₂
    simp only [M, if_neg hj]
    linear_combination h i 0 j k hij hk.symm (Ne.symm hj) hk0.symm
  choose L hL using hr
  exact ⟨L, M, hL⟩

namespace Two

theorem twice (h2 : (2 : K) = 0) (x : K) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

theorem add_zero_iff (h2 : (2 : K) = 0) (x y : K) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    linear_combination h - y * h2
  intro h
  exact h ▸ twice h2 x

theorem five_sum (h2 : (2 : K) = 0) (x : K) : (∑ _ : Idx, x) = x := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linear_combination 2 * x * h2

theorem rect_sums (h2 : (2 : K) = 0) {C : Mat K}
    (hd : ∀ i, C i i = 0) (hr : Rectangle C) :
    (∑ i, rowSum C i) = 0 ∧
    ∃ s : K, ∀ i j, i ≠ j → C i j = colSum C i + rowSum C j + s := by
  obtain ⟨L, M, hLM⟩ := hr.decompose
  have he (i j : Idx) : C i j = L i + M j - (if i = j then L i + M i else 0) := by
    by_cases hij : i = j
    · simp [hij, hd]
    simp [hij, hLM i j hij]
  have hrow (i : Idx) : rowSum C i = (∑ j, M j) - M i := by
    simp_rw [rowSum, he i, sum_sub_distrib, sum_add_distrib]
    rw [five_sum h2]
    simp only [sum_ite_eq, mem_univ, if_true]
    ring
  have hcol (i : Idx) : colSum C i = (∑ j, L j) - L i := by
    simp_rw [colSum, fun j ↦ he j i, sum_sub_distrib, sum_add_distrib]
    rw [five_sum h2]
    simp only [sum_ite_eq', mem_univ, if_true]
    ring
  constructor
  · simp_rw [hrow, sum_sub_distrib, five_sum h2, sub_self]
  refine ⟨-((∑ j, L j) + ∑ j, M j), ?_⟩
  intro i j hij
  rw [hLM i j hij, hcol, hrow]
  linear_combination (L i + M j) * h2

end Two
end Rota.Field5
