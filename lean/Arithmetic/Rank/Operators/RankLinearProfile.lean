import Arithmetic.Rank.Operators.RankLinearLevels

/-! The exact minimum at level N is a running minimum of the graph profile. -/
namespace RankLinear
open RankGap.Graph922 RankGap.Profiles
noncomputable section
variable {α I J K : Type*} [Field K] [Fintype α] [Fintype I] [Fintype J]

namespace Realizes
variable {G : SimpleGraph α} {A : ℕ → Set ℝ} (h : Realizes K G A)
include h

theorem least_level {N : ℕ} (hn : 0 < N) :
    ∃ d, 0 < d ∧ d ≤ N ∧
      IsLeast (A N) ((cost α:ℝ) + (least K G d:ℝ)/d) ∧
      ∀ r, 0 < r → r ≤ N → (least K G d:ℝ)/d ≤ (least K G r:ℝ)/r := by
  let t (r : ℕ) := (least K G r:ℝ)/r
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image (Finset.Icc 1 N) t
    ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨h0,h₁⟩ := Finset.mem_Icc.mp hd
  refine ⟨d,h0,h₁,⟨h.1 d N h0 h₁ _ (minimum K G d).1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨r,hr,hr',he⟩ := h.2 N hn x hx
    exact (add_le_add_left (hmin r (Finset.mem_Icc.mpr ⟨hr,hr'⟩)) _).trans he
  · exact fun r hr hr' => hmin _ (Finset.mem_Icc.mpr ⟨hr,hr'⟩)

theorem at_level {N : ℕ} (hn : 0 < N) :
    delta A ∈ A N ↔ ∃ d, 0 < d ∧ d ≤ N ∧ fractionalHaemers K G = (least K G d:ℝ)/d := by
  rw [h.value]
  constructor
  · intro hx
    obtain ⟨d,hd,h₁,he⟩ := h.2 N hn _ hx
    exact ⟨d,hd,h₁,le_antisymm (value_le hd (minimum K G d).1)
      (le_of_add_le_add_left he)⟩
  · rintro ⟨d,hd,h₁,he⟩
    rw [he]
    exact h.1 d N hd h₁ _ (minimum K G d).1

end Realizes

theorem expansion (G : SimpleGraph α) {N : ℕ} (X : Input α (Fin N) K) :
    (cost α : ℝ) * X.rank ≤ ((build G).amp X).rank := by
  by_cases hn : 0 < N
  · obtain ⟨d,hd,_,h⟩ := extract G X hn
    have hl : cost α * X.rank ≤ ((build G).amp X).rank := by
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans h
    exact_mod_cast hl
  · have h0 : N = 0 := by omega
    subst N
    have hz : X.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using X.rank_le_card_width)
    simp [hz]

end
end RankLinear
