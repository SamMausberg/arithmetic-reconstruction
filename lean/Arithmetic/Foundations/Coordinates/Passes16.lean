import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The discrete comparison argument for repeated flag multiplication.
D is the discrepancy of the ordered partial sums. The interface takes
the two alternatives for one pass as hypotheses. No finiteness of the
subobject lattice is needed for the comparison.
-/

namespace Passes16

open Finset

theorem discreteMaximum (n : ℕ) (g : ℕ → ℚ)
    (left : g 0 ≤ 0) (right : g n ≤ 0)
    (middle : ∀ j : ℕ, 0 < j → j < n →
      g j ≤ 0 ∨ 2 * g j ≤ g (j - 1) + g (j + 1)) :
    ∀ j ≤ n, g j ≤ 0 := by
  obtain ⟨i, hi, htop⟩ := exists_max_image (range (n + 1)) g
    ⟨0, mem_range.mpr (by omega)⟩
  have maximum : g i ≤ 0 := by
    by_contra! pos
    have descend : ∀ j : ℕ, j ≤ n → g j = g i → False := by
      intro j
      induction j with
      | zero =>
        intro _ he
        linarith
      | succ j ih =>
        intro hj he
        have lt : j + 1 < n := by
          rcases Nat.eq_or_lt_of_le hj with h | h
          · rw [h] at he
            linarith
          · exact h
        rcases middle (j+1) (by omega) lt with h | h
        · linarith
        have a := htop j (mem_range.mpr (by omega))
        have b := htop (j+1+1) (mem_range.mpr (by omega))
        rw [Nat.add_sub_cancel] at h
        exact ih (by omega) (by linarith)
    have li := mem_range.mp hi
    exact descend i (by omega) rfl
  intro j hj
  exact (htop j (mem_range.mpr (by omega))).trans maximum

def cap (k : ℚ) (n j : ℕ) : ℚ := k * j * ((n : ℚ) - j) / 2

lemma cap_curvature (k : ℚ) (n j : ℕ) (hj : 0 < j) :
    2 * cap k n j - cap k n (j-1) - cap k n (j+1) = k := by
  unfold cap
  rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  ring

/-- Bounded *unnormalized* error after an arbitrary number of passes. -/
theorem discrepancy (n : ℕ) (k : ℚ) (hk : 0 ≤ k) (D : ℕ → ℕ → ℚ)
    (zero : ∀ j, D 0 j = 0)
    (ends : ∀ r, D r 0 = 0 ∧ D r n = 0)
    (step : ∀ r j, 0 < j → j < n →
        D (r+1) j ≤ D r j ∨
        2 * D (r+1) j - D (r+1) (j-1) - D (r+1) (j+1) ≤ k) :
    ∀ r j : ℕ, j ≤ n → D r j ≤ cap k n j := by
  intro r
  induction r with
  | zero =>
    intro j hj
    rw [zero]
    have h : (j : ℚ) ≤ n := by exact_mod_cast hj
    exact div_nonneg (mul_nonneg (mul_nonneg hk (Nat.cast_nonneg _))
      (sub_nonneg.mpr h)) (by norm_num)
  | succ r ih =>
    have h := discreteMaximum n (fun j => D (r+1) j - cap k n j)
      (by simp [cap, (ends (r+1)).1]) (by simp [cap, (ends (r+1)).2])
      (by
        intro j hj hn
        rcases step r j hj hn with dec | bend
        · exact Or.inl (sub_nonpos.mpr (dec.trans (ih j hn.le)))
        · right
          linarith [cap_curvature k n j hj])
    exact fun j hj => sub_nonpos.mp (h j hj)

/-- Take first differences. Both bounds use the same C, not twice C. -/
lemma first_difference (before after C a target : ℚ)
    (h₁ : 0 ≤ before ∧ before ≤ C)
    (h₂ : 0 ≤ after ∧ after ≤ C)
    (h : after - before = target - a) :
    target - C ≤ a ∧ a ≤ target + C := by
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A grid cut with the stated margin falls in a gap longer than a pass. -/
lemma cut (a b c d μ ν C k r : ℚ)
    (ha : a ≤ r*μ + C) (hb : r*ν - C ≤ b)
    (hμ : μ ≤ c) (hc : c ≤ d)
    (hr : 0 ≤ r) (margin : 2*C+k < r*(ν-d)) :
    a ≤ r*c+C ∧ r*c+C+k < b := by
  have h₁ := mul_le_mul_of_nonneg_left hμ hr
  have h₂ := mul_le_mul_of_nonneg_left hc hr
  constructor <;> nlinarith

/-- Once a step persists, its score must achieve the supporting line.
The continuation has no a priori bound on its number of passes. -/
theorem persistent (D : ℕ → ℚ) (initial : ℕ) (gap : ℚ)
    (nonneg : ∀ r, 0 ≤ D r) (support : 0 ≤ gap)
    (step : ∀ r, initial ≤ r → D (r+1) = D r - gap) : gap = 0 := by
  have telescope : ∀ m : ℕ, D (initial + m) = D initial - m * gap := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, step _ (by omega), ih, Nat.cast_succ]
      ring
  by_contra h
  have pos : 0 < gap := lt_of_le_of_ne support (Ne.symm h)
  obtain ⟨m, hm⟩ := exists_nat_gt (D initial / gap)
  have strict := (div_lt_iff₀ pos).mp hm
  linarith [nonneg (initial + m), telescope m]

/-- The actual endpoint bounds used in the shorter extraction argument.
Apply to the quotient on the right and to the subobject on the left. -/
lemma endpoints (n : ℕ) (k : ℚ) (hn : 1 ≤ n) :
    cap k n 1 = k * (n - (1:ℚ)) / 2 ∧
    cap k n (n-1) = k * (n - (1:ℚ)) / 2 := by
  unfold cap
  rw [Nat.cast_sub hn, Nat.cast_one]
  constructor <;> ring

lemma exact_cut (a b c μ ν C r : ℚ)
    (ha : a ≤ r*μ + C) (hb : r*ν - C ≤ b)
    (hμ : μ ≤ c) (hr : 0 ≤ r) (margin : 2*C < r*(ν-c)) :
    a ≤ r*c+C ∧ r*c+C < b := by
  have h := mul_le_mul_of_nonneg_left hμ hr
  constructor <;> linarith

/-- The gap comparison for greedy updates of submodular base vectors.
A is any current set containing the j largest errors. -/
lemma greedy_step (load ideal shift old g : ℚ)
    (h : load - shift * ideal ≤ old) (hg : g ≤ ideal) :
    (load + g) - (shift+1)*ideal ≤ old := by linarith

end Passes16
