import Arithmetic.Rank.Operators.RankLinearBuild

/-!
A single comparison of sets at every level controls the infimum, its
attainment and the first amplification needed for any threshold.
-/
namespace RankLinear
open RankGap.Graph922 RankGap.Profiles Selector
noncomputable section
variable {α I J K : Type*} [Field K] [Fintype α] [Fintype I] [Fintype J]

def level (K : Type*) [Field K] (F : Selector I J) (N : ℕ) : Set ℝ :=
  {x | ∃ X : Matrix (I × Fin N) (I × Fin N) K, 0 < X.rank ∧
    x = ((F.amp X).rank : ℝ) / X.rank}

def allLevels (A : ℕ → Set ℝ) : Set ℝ := {x | ∃ N, 0 < N ∧ x ∈ A N}

def delta (A : ℕ → Set ℝ) : ℝ := sInf (allLevels A)

def Realizes (K : Type*) [Field K] (G : SimpleGraph α) (A : ℕ → Set ℝ) : Prop :=
  (∀ d N, 0 < d → d ≤ N → ∀ r ∈ rankSet K G d,
    (cost α : ℝ) + (r:ℝ) / d ∈ A N) ∧
  (∀ N, 0 < N → ∀ x ∈ A N, ∃ d, 0 < d ∧ d ≤ N ∧ (cost α : ℝ) +
    (least K G d:ℝ) / d ≤ x)

theorem builds (K : Type*) [Field K] (G : SimpleGraph α) :
    Realizes K G (level K (build G)) := by
  constructor
  · rintro d N hd h r ⟨M,hM,rfl⟩
    obtain ⟨Y,hy,hf⟩ := (build G).lift_ranks (write M) h
    rw [rank_write] at hy
    rw [upper G M hM] at hf
    refine ⟨Y,by omega,?_⟩
    rw [hy,hf]
    push_cast
    have h0 : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  · rintro N hn _ ⟨X,hx,rfl⟩
    obtain ⟨d,hd,hN,h⟩ := extract G X hn
    refine ⟨d,hd,hN,?_⟩
    have h0 : (0:ℝ) < d := by exact_mod_cast hd
    have h1 : (0:ℝ) < X.rank := by exact_mod_cast hx
    rw [show (cost α:ℝ) + (least K G d:ℝ) / d =
      ((cost α:ℝ) * d + (least K G d:ℝ)) / d by rw [add_div,mul_div_cancel_right₀ _ h0.ne'],
      div_le_div_iff₀ h0 h1]
    exact_mod_cast h

namespace Realizes
variable {G : SimpleGraph α} {A : ℕ → Set ℝ} (h : Realizes K G A)
include h

theorem threshold {N : ℕ} (hn : 0 < N) (t : ℝ) :
    (∃ x ∈ A N, x ≤ cost α + t) ↔ (∃ d, 0 < d ∧ d ≤ N ∧
      (least K G d:ℝ) / d ≤ t) := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨d,hd,hN,he⟩ := h.2 N hn x hx
    exact ⟨d,hd,hN,le_of_add_le_add_left (he.trans hb)⟩
  · rintro ⟨d,hd,hN,he⟩
    exact ⟨_,h.1 d N hd hN _ (minimum K G d).1,add_le_add_left he _⟩

theorem glb : IsGLB (allLevels A) ((cost α:ℝ) + fractionalHaemers K G) := by
  constructor
  · rintro x ⟨N,hn,hx⟩
    obtain ⟨d,hd,_,he⟩ := h.2 N hn x hx
    exact (add_le_add_left (value_le hd (minimum K G d).1) _).trans he
  · intro z hz
    rw [← sub_le_iff_le_add']
    apply le_csInf (ratios_nonempty K G)
    rintro x ⟨d,hd,r,hr,rfl⟩
    exact sub_le_iff_le_add'.mpr (hz ⟨d,hd,h.1 d d hd le_rfl r hr⟩)

theorem value : delta A = (cost α:ℝ) + fractionalHaemers K G := by
  have he : (allLevels A).Nonempty :=
    ⟨_,1,Nat.one_pos,h.1 1 1 Nat.one_pos le_rfl _ (minimum K G 1).1⟩
  exact (isGLB_csInf he ⟨_,h.glb.1⟩).unique h.glb

theorem attainment : delta A ∈ allLevels A ↔ fractionalHaemers K G ∈ ratios K G := by
  rw [h.value]
  constructor
  · rintro ⟨N,hn,hx⟩
    obtain ⟨d,hd,_,he⟩ := h.2 N hn _ hx
    exact ⟨d,hd,_,(minimum K G d).1,
      le_antisymm (value_le hd (minimum K G d).1) (le_of_add_le_add_left he)⟩
  · rintro ⟨d,hd,r,hr,he⟩
    rw [he]
    exact ⟨d,hd,h.1 d d hd le_rfl _ hr⟩

end Realizes
end
end RankLinear
