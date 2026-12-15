import Mathlib.Tactic.Group
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the last three unknown entries and the doubling relation
from the four remaining comparisons in the table of graphs.
The calculation uses no commutativity assumption. It also applies in a
quotient group where equality means agreement up to vanishing rank. -/
namespace TenGraphs
variable {G : Type*} [Group G]

def checks (M T X C Y : G) : Prop :=
  C * T⁻¹ = M ∧ C * X⁻¹ = M * T⁻¹ ∧ Y * X⁻¹ = M⁻¹ ∧ Y⁻¹ = M * T⁻¹

theorem close {M T : G} :
    (M⁻¹ * T ^ 2)⁻¹ = M * T⁻¹ ↔ M * T = T ^ 2 * M := by
  constructor
  · intro h
    calc
      M * T = T ^ 2 * (M⁻¹ * T ^ 2)⁻¹ * T := by group
      _ = T ^ 2 * M := by rw [h]; group
  · intro h
    calc
      (M⁻¹ * T ^ 2)⁻¹ = (T ^ 2)⁻¹ * (M * T) * T⁻¹ := by group
      _ = M * T⁻¹ := by rw [h]; group

theorem row_iff (M T X C Y : G) :
    checks M T X C Y ↔
    X = T ^ 2 ∧ C = M * T ∧ Y = M⁻¹ * T ^ 2 ∧ M * T = T ^ 2 * M := by
  constructor
  · rintro ⟨hc, hx, hy, he⟩
    have ec := mul_inv_eq_iff_eq_mul.mp hc
    subst C
    have ex : X = T ^ 2 := by
      apply mul_left_cancel (a := M * T⁻¹)
      calc
        M * T⁻¹ * X = M * T := (mul_inv_eq_iff_eq_mul.mp hx).symm
        _ = M * T⁻¹ * T ^ 2 := by group
    subst X
    have ey := mul_inv_eq_iff_eq_mul.mp hy
    subst Y
    exact ⟨rfl, rfl, rfl, close.mp he⟩
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact ⟨by group, by group, by group, close.mpr h⟩

end TenGraphs

namespace TenGraphs

/-- The right side of the closed-cone inequality before division by `2^L`. -/
noncomputable def bound (L : ℕ) (p v : ℝ) : ℝ :=
  p + (2 ^ L * ((L : ℝ) - 1) + 1) * v

/-- Put `b L = dim K_(2^L)`. Keep the first translate free of charge.
The term in `e` disappears after passage to a normalized limit. -/
theorem doubling_bound {s p v e : ℝ} (b : ℕ → ℝ)
    (base : b 0 = s)
    (step : ∀ L, 2 * b L - 2 * (2 ^ L - 1) * v - 2 * 2 ^ L * e ≤ b (L + 1))
    (cap : ∀ L, b L ≤ p + (2 ^ L - 1) * v + 2 ^ L * e) (L : ℕ) :
    2 ^ L * s ≤ bound L p v + 2 ^ L * ((L : ℝ) + 1) * e := by
  have loss : 2 ^ L * s ≤
      b L + (2 ^ L * ((L : ℝ) - 2) + 2) * v + 2 ^ L * (L : ℝ) * e := by
    induction L with
    | zero => rw [base]; simp
    | succ L ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, step L]
  unfold bound
  linarith only [loss, cap L]

/-- The sign of this difference tells which of two consecutive
constraints is tighter. -/
theorem adjacent_difference (k : ℕ) (p v : ℝ) :
    bound (k + 1) p v - 2 * bound k p v = (2 ^ (k + 1) - 1) * v - p := by
  unfold bound
  rw [pow_succ, Nat.cast_succ]
  ring

/-- On one interval the entire infinite family reduces to a single inequality. -/
theorem active_segment {s p v : ℝ} (hv : 0 ≤ v) {k : ℕ}
    (left : (2 ^ k - 1) * v ≤ p) (right : p ≤ (2 ^ (k + 1) - 1) * v) :
    (∀ L : ℕ, 2 ^ L * s ≤ bound L p v) ↔ 2 ^ k * s ≤ bound k p v := by
  refine ⟨fun h => h k, fun h L => ?_⟩
  have grow : Monotone (fun j : ℕ => ((2 : ℝ) ^ j - 1) * v) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) 1) hv
  rcases le_total k L with hL | hL
  · induction L, hL using Nat.le_induction with
    | base => exact h
    | succ i hi ih =>
      have u := right.trans (grow (Nat.succ_le_succ hi))
      change p ≤ (2 ^ (i + 1) - 1) * v at u
      rw [pow_succ]
      linarith only [u, ih, adjacent_difference i p v]
  · induction hL using Nat.decreasingInduction with
    | self => exact h
    | of_succ i hi ih =>
      have u := (grow hi).trans left
      change (2 ^ (i + 1) - 1) * v ≤ p at u
      rw [pow_succ] at ih
      linarith only [u, ih, adjacent_difference i p v]

/-- An integer corner from the zero-sum cycle meets both adjacent lines. -/
theorem corner (k : ℕ) :
    bound k (2 ^ k - 1) 1 = 2 ^ k * (k : ℝ) ∧
    bound k (2 ^ (k + 1) - 1) 1 = 2 ^ k * ((k : ℝ) + 1) := by
  unfold bound
  rw [pow_succ]
  constructor <;> ring


end TenGraphs
