import Arithmetic.Bases.Packing.RotaReachBounds

/-!
# Almost linear deficit for the column search
-/
noncomputable section
open Real
namespace Rota.Girth

lemma reach_of_order {n d : ℕ} (hd : 0 < d)
    (h : (d:ℝ) ≤ n * exp (-√(log 2 * log n)) / 100000) :
    100000*(d:ℝ) * exp (√(log 2 * log (10*d))) ≤ n := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (by norm_num),le_div_iff₀ (exp_pos _),mul_comm (d:ℝ)] at h
  have h₀ := (le_mul_of_one_le_right (show 0 ≤ 100000*(d:ℝ) by positivity)
    (one_le_exp_iff.mpr (sqrt_nonneg (log 2 * log (n:ℝ))))).trans h
  apply le_trans _ h
  have h₁ : log (10*(d:ℝ)) ≤ log n := log_le_log (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₁ (log_nonneg (by norm_num)))))
    (by positivity)

def searchThreshold (ε : ℝ) : ℕ :=
  ⌈exp (max (4/ε^2) (2*log 100000/ε))⌉₊

lemma search_comparison {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : searchThreshold ε ≤ n) :
    (n:ℝ)^(1-ε) ≤ n * exp (-√(log 2 * log n)) / 100000 := by
  have h₀ : exp (max (4/ε^2) (2*log 100000/ε)) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hn₀ : 0 < (n:ℝ) := (exp_pos _).trans_le h₀
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((le_log_iff_exp_le hn₀).mpr h₀)
  have hx : 0 < log n := lt_of_lt_of_le (by positivity) h₁
  have hs : √(log 2 * log n) ≤ log n * ε / 2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h₃ := (div_le_iff₀ (by positivity : 0 < ε^2)).mp h₁
    have h₄ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right h₄ hx.le,mul_le_mul_of_nonneg_right h₃ hx.le]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 100000)).mpr
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by norm_num), log_rpow hn₀,log_mul hn₀.ne' (by positivity),log_exp]
  linarith [(div_le_iff₀ he).mp h₂]

end Rota.Girth
