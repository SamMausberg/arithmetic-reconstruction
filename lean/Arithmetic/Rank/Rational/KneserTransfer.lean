import Arithmetic.Rank.Rational.KneserBuild
import Arithmetic.Rank.Rational.KneserGlue
import Arithmetic.Rank.Profiles.GraphSpectra

/-!
# The one-unit error survives a change of denominator

The slope is prescribed even if the size at which the error vanishes
does not exist. The equality test uses the original exact size.
-/
namespace RankGap.Kneser.Lift
open Graph922 Profiles
noncomputable section

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K] [Nonempty α]
    {G : SimpleGraph α} {m f N d e : ℕ}

theorem cell (hm : 0 < m) (ht : 2*m < f+3) (he : e ≤ 1)
    (h : IsLeast (rankSet K G d) (3*d+e)) :
    IsLeast (rankSet K (graph G f m) (m*d)) ((f+3)*d + e) := by
  have hl (a : ℕ) (ha : a ∈ rankSet K (graph G f m) (m*d)) : (f+3)*d + e ≤ a := by
    have hx := lower hm ht ha
    rw [mul_left_comm] at hx
    have hh := Nat.le_of_mul_le_mul_left hx hm
    rcases hh.eq_or_lt with h₁|h₁
    · rw [h₁] at hx
      obtain ⟨b,hb,r,hr,hr'⟩ := lower_exact hm ht ha (by rw [mul_left_comm,h₁])
      have hbd := Nat.eq_of_mul_eq_mul_left hm hb
      subst b
      have hu := h.2 hr
      omega
    omega
  obtain ⟨a,ha,hle⟩ := upper m f h.1 (Nat.le_add_right _ _)
  rw [←add_assoc,←add_mul] at hle
  exact ⟨(le_antisymm hle (hl a ha)) ▸ ha,fun _ ha' => hl _ ha'⟩

/-- The denominator does not need to be reduced. -/
theorem transfer (hm : 0 < m) (ht : 2*m < f+3)
    {c : ℕ → ℕ} (hc : ∀ d, 0 < d → c d ≤ 1)
    (h : ∀ d, 0 < d → IsLeast (rankSet K G d) (3*d+c d)) :
    fractionalHaemers K (graph G f m) = ((f+3:ℕ):ℝ)/m ∧
    (∀ d, 0 < d → IsLeast (rankSet K (graph G f m) (m*d)) ((f+3)*d+c d)) ∧
    (∀ n, 0 < n → (optimal K (graph G f m) n ↔ ∃ d, n = m*d ∧ c d = 0)) := by
  have hr (d : ℕ) (hd : 0 < d) := cell hm ht (hc d hd) (h d hd)
  have hv : fractionalHaemers K (graph G f m) = ((f+3:ℕ):ℝ)/m :=
    rate hm (fun _ _ _ ha => lower hm ht ha)
      (fun d hd => ⟨_,(hr d hd).1,Nat.add_le_add_left (hc d hd) _⟩)
  refine ⟨hv,hr,?_⟩
  intro n hn
  rw [rational_eq hm hv]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨d,rfl,b,hb,hb'⟩ := lower_exact hm ht ha he
    have hd := Nat.pos_of_mul_pos_left hn
    have hle := (h d hd).2 hb
    exact ⟨d,rfl,by omega⟩
  rintro ⟨d,rfl,he⟩
  have ha := (hr d (Nat.pos_of_mul_pos_left hn)).1
  rw [he,Nat.add_zero] at ha
  exact ⟨_,ha,mul_left_comm _ _ _⟩

def change (G : SimpleGraph α) (t m : ℕ) := graph G (t-3) m

theorem change_profile {t : ℕ} (hm : 0 < m) (ht : 2*m < t)
    {c : ℕ → ℕ} (hc : ∀ d, 0 < d → c d ≤ 1)
    (h : ∀ d, 0 < d → IsLeast (rankSet K G d) (3*d+c d)) :
    fractionalHaemers K (change G t m) = (t:ℝ)/m ∧
    (∀ d, 0 < d → IsLeast (rankSet K (change G t m) (m*d)) (t*d+c d)) ∧
    (∀ n, 0 < n → (optimal K (change G t m) n ↔ ∃ d, n = m*d ∧ c d = 0)) := by
  have h' := transfer (f:=t-3) hm (by omega) hc h
  rw [Nat.sub_add_cancel (show 3 ≤ t by omega)] at h'
  exact h'

end
end RankGap.Kneser.Lift
