import Arithmetic.Bases.LabelledGirth.RotaGirthScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choosing the depth of the column search
All logarithms are natural. These estimates apply uniformly in the deficit.
-/
noncomputable section
open Real
namespace Rota.Girth

lemma depth_cap {d : ℝ} (hd : 1 ≤ d) :
    √(log (10*d) / log 2) ≤ 4*d := by
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have h₀ : 0 < 10*d := by linarith
  have h := log_le_sub_one_of_pos (show 0 < 10*d/2 by positivity)
  rw [log_div h₀.ne' (by norm_num)] at h
  refine sqrt_le_iff.mpr ⟨by linarith,(div_le_iff₀ (by linarith : 0 < log 2)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (4*d))]

lemma depth_bounds {d : ℕ} (hd : 0 < d) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ 4*d ∧ 10*d < (2^(T+3))^T ∧
      (2:ℝ)^(T+3) ≤ 16 * exp (√(log 2 * log (10*d))) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hy : 0 < log (10*(d:ℝ)) := log_pos (by linarith)
  let x := √(log (10*(d:ℝ)) / log 2)
  let T := ⌈x⌉₊
  have hx : 0 < x := sqrt_pos.2 (div_pos hy hl)
  have hT : 0 < T := Nat.ceil_pos.2 hx
  have ht : T ≤ 4*d := Nat.ceil_le.mpr (by push_cast; exact depth_cap hd')
  have xl : x^2 = log (10*(d:ℝ)) / log 2 := sq_sqrt (div_pos hy hl).le
  refine ⟨T,hT,ht,?_,?_⟩
  · have H : 10*(d:ℝ) ≤ (2:ℝ)^(T*T) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      push_cast
      rw [← div_le_iff₀ hl, ← xl, sq]
      exact mul_self_le_mul_self hx.le (Nat.le_ceil x)
    have H' : 10*d ≤ 2^(T*T) := by exact_mod_cast H
    rw [← pow_mul]
    exact H'.trans_lt (pow_lt_pow_right₀ (by decide) (by nlinarith))
  · have hxl : √(log 2 * log (10*(d:ℝ))) = x * log 2 := by
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      calc
        _ = x^2 * log 2 * log 2 := by rw [xl,div_mul_cancel₀ _ hl.ne']; ring
        _ = _ := by ring
    have h4 : (16:ℝ) = exp (4*log 2) := by
      have H := exp_nat_mul (log 2) 4
      rw [exp_log (by norm_num)] at H
      norm_num at H
      exact H.symm
    have hTx : (T:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
    rw [hxl,h4,← exp_add,← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    nlinarith

theorem reach_numbers {n d : ℕ} (hd : 0 < d)
    (h : 100000*(d:ℝ) * exp (√(log 2 * log (10*d))) ≤ n) :
    ∃ T : ℕ, 1 ≤ T ∧ 100000*d ≤ n ∧ 1000*(T+1)*(d+T+1) ≤ n ∧
      1000*2^(T+3)*(d+T+1) ≤ n ∧ 10*d < (2^(T+3))^T := by
  obtain ⟨T,hT,ht,hpow,hk⟩ := depth_bounds hd
  have hbig : 100000*(d:ℝ) ≤ n :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (sqrt_nonneg _))) h
  have h₂ : 1000*2^(T+3)*(d+T+1) ≤ n := by
    have hdT : (d:ℝ)+T+1 ≤ 6*d := by exact_mod_cast (show d+T+1 ≤ 6*d by omega)
    have h₂' : 1000*(2:ℝ)^(T+3)*(d+T+1) ≤ n := calc
      1000*(2:ℝ)^(T+3)*(d+T+1)
          ≤ 1000*(16*exp (√(log 2 * log (10*d))))*(6*d) := by gcongr
      _ = 96000*d*exp (√(log 2 * log (10*d))) := by ring
      _ ≤ 100000*d*exp (√(log 2 * log (10*d))) := by gcongr; norm_num
      _ ≤ n := h
    exact_mod_cast h₂'
  have h₁ : T+1 ≤ 2^(T+3) := by
    have : T+3 < 2^(T+3) := Nat.lt_two_pow_self
    omega
  exact ⟨T,hT,by exact_mod_cast hbig,le_trans (by gcongr) h₂,h₂,hpow⟩

end Rota.Girth
