import Arithmetic.Bases.LabelledGirth.RotaGirthInputs

/-!
# Threshold with leading constant two
For each ε > 0 we obtain one integer threshold, uniform in d.
Small d may be increased, since this weakens the independence hypothesis.
-/
noncomputable section
open Real Filter
namespace Rota.Girth

def lowerBound (a : ℕ) (ε : ℝ) : ℕ :=
  ⌈max (exp (1000000*a)) ((2+ε)*(1000*(a:ℝ))^2)⌉₊

theorem estimates {n d a : ℕ} {ε : ℝ} (he : 0 < ε)
    (ha : 1000 ≤ a) (hea : 64 ≤ ((a:ℝ)-1)*ε)
    (hn : lowerBound a ε ≤ n) (hd : (2+ε)*(d:ℝ)^2 ≤ n*log n) :
    ∃ b p s₀ t, Params n (max d (1000*a)) a b p s₀ t := by
  have h₀ : max (exp (1000000*a)) ((2+ε)*(1000*(a:ℝ))^2) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₀
  have hn₀ : 0 < (n:ℝ) := (exp_pos _).trans_le h₁
  have hx : 1000000*(a:ℝ) ≤ log n := (le_log_iff_exp_le hn₀).mpr h₁
  have ha' : 1000 ≤ (a:ℝ) := by exact_mod_cast ha
  have h : (2+ε)*(↑(max d (1000*a)):ℝ)^2 ≤ n*log n := by
    rcases le_total d (1000*a) with H | H
    · rw [max_eq_right H]
      push_cast
      exact h₂.trans (le_mul_of_one_le_right hn₀.le (by linarith))
    · rwa [max_eq_left H]
  have w : Scale (n:ℝ) (max d (1000*a) : ℕ) a (log n) (exp (log n/16)) :=
    ⟨ha',by exact_mod_cast le_max_right d (1000*a),hx,rfl,exp_log hn₀,
      le_trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ 2+ε)) h⟩
  exact params_of_scale w hea h

theorem parameters {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, (2+ε)*(d:ℝ)^2 ≤ n*log n →
      ∃ d' a b p s₀ t, d ≤ d' ∧ Params n d' a b p s₀ t := by
  let a := ⌈1000 + 64/ε⌉₊
  have h : 1000 + 64/ε ≤ a := Nat.le_ceil _
  have ha : 1000 ≤ a := by
    have : 1000 ≤ (a:ℝ) := by linarith [div_pos (by norm_num : 0 < (64:ℝ)) he]
    exact_mod_cast this
  have he' : 64 ≤ ((a:ℝ)-1)*ε := (div_le_iff₀ he).mp (by linarith)
  refine ⟨lowerBound a ε,fun n hn d hd => ?_⟩
  obtain ⟨b,p,s₀,t,hp⟩ := estimates he ha he' hn hd
  exact ⟨_,a,b,p,s₀,t,le_max_left _ _,hp⟩

end Rota.Girth
