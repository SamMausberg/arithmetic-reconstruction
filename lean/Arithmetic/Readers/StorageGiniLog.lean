import Arithmetic.Readers.StorageBinary

/-!
Elementary scalar estimates used in the entropy versus variance bound.
For t below 1 we have G(t) ≥ (t−1)²/2. Above 1 the ratio G(t)/(t−1)²
decreases. A separate two-point estimate handles the binary alphabet.
-/
noncomputable section
open Real
namespace ExactStorage

def gRem (t : ℝ) := t * log t - t + 1

@[simp] lemma gRem_one : gRem 1 = 0 := by norm_num [gRem]

lemma gRem_deriv {t : ℝ} (h : 0 < t) : HasDerivAt gRem (log t) t := by
  have d := hasDerivAt_id' t
  have p := (((d.mul (d.log h.ne')).sub d).add_const 1)
  convert p using 1
  field_simp
  ring

lemma log_mid_deriv {t : ℝ} (h : 0 < t) :
    HasDerivAt (fun x : ℝ => (x+1)*log x - 2*(x-1)) (log t - 1 + 1/t) t := by
  have d := hasDerivAt_id' t
  have p := ((d.add_const 1).mul (d.log h.ne')).sub ((d.sub_const 1).const_mul 2)
  convert p using 1
  field_simp
  ring

lemma log_mid {t : ℝ} (h : 1 ≤ t) : 2*(t-1) ≤ (t+1)*log t := by
  have p : MonotoneOn (fun x : ℝ => (x+1)*log x - 2*(x-1)) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy =>
        (log_mid_deriv (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt
    · exact fun y hy =>
        (log_mid_deriv (zero_lt_one.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt
    intro y hy
    have yp : 0 < y := zero_lt_one.trans_le (interior_subset hy)
    rw [(log_mid_deriv yp).deriv]
    have g := log_le_sub_one_of_pos (inv_pos.mpr yp)
    rw [log_inv] at g
    rw [one_div]
    linarith only [g]
  have v := p (Set.left_mem_Ici) h h
  simpa only [log_one,mul_zero,sub_self,sub_zero,sub_nonneg] using v

private def gauss (x : ℝ) := gRem x - (x-1)^2/2

private lemma gauss_deriv {t : ℝ} (h : 0 < t) :
    HasDerivAt gauss (log t - (t-1)) t := by
  have d := (((hasDerivAt_id' t).sub_const 1).pow 2).div_const 2
  have p := (gRem_deriv h).sub d
  convert p using 1
  ring

private lemma gauss_anti : AntitoneOn gauss (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun y hy => (gauss_deriv hy).continuousAt.continuousWithinAt
  · exact fun y hy => (gauss_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
  intro y hy
  have yp : 0 < y := interior_subset hy
  rw [(gauss_deriv yp).deriv]
  exact sub_nonpos.mpr (log_le_sub_one_of_pos yp)

lemma gRem_small {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    (t-1)^2/2 ≤ gRem t := by
  rcases a.eq_or_lt with a|a
  · rw [←a]; norm_num [gRem]
  have p := gauss_anti a (show 1 ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr zero_lt_one) b
  simpa [gauss] using p

lemma gRem_large {t : ℝ} (h : 1 ≤ t) : gRem t ≤ (t-1)^2/2 := by
  have p := gauss_anti (show 1 ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr zero_lt_one)
    (zero_lt_one.trans_le h) h
  simpa [gauss] using p

def tailRatio (t : ℝ) := gRem t / (t-1)^2

lemma tailRatio_deriv {t : ℝ} (h : 1 < t) :
    HasDerivAt tailRatio ((2*(t-1) - (t+1)*log t)/(t-1)^3) t := by
  have ht : 0 < t-1 := sub_pos.mpr h
  have d : HasDerivAt (fun x : ℝ => (x-1)^2) (2*(t-1)) t := by
    simpa using ((hasDerivAt_id' t).sub_const 1).pow 2
  have p := (gRem_deriv (zero_lt_one.trans h)).div d (by positivity)
  convert p using 1
  unfold gRem
  field_simp
  ring

lemma tailRatio_anti : AntitoneOn tailRatio (Set.Ioi 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun y hy => (tailRatio_deriv hy).continuousAt.continuousWithinAt
  · exact fun y hy => (tailRatio_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
  intro y hy
  have yp : 1 < y := interior_subset hy
  rw [(tailRatio_deriv yp).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (log_mid yp.le))
    (pow_nonneg (sub_nonneg.mpr yp.le) 3)

lemma tailRatio_le {q : ℝ} (h : 1 < q) : tailRatio q ≤ 1/2 := by
  have p : 0 < (q-1)^2 := sq_pos_of_pos (sub_pos.mpr h)
  rw [tailRatio,div_le_iff₀ p]
  linarith only [gRem_large h.le]

lemma gRem_tail {t q : ℝ} (h : 1 ≤ t) (b : t ≤ q) :
    tailRatio q * (t-1)^2 ≤ gRem t := by
  rcases h.eq_or_lt with h|h
  · simp [←h]
  have p := tailRatio_anti h (h.trans_le b) b
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h))).mp p

end ExactStorage
end
