import Arithmetic.Readers.StorageGiniLog

/-! Scalar estimates and constants for the divergence lower bound. -/
noncomputable section
open Real
namespace ExactStorage

private def twin (x : ℝ) := gRem (1+x) + gRem (1-x) - x^2

private lemma twin_deriv {x : ℝ} (a : 0 ≤ x) (b : x < 1) :
    HasDerivAt twin (log (1+x) - log (1-x) - 2*x) x := by
  have u := (hasDerivAt_id' x).const_add 1
  have v := (hasDerivAt_id' x).const_sub 1
  have p := (gRem_deriv (show 0 < 1+x by linarith)).comp x u
  have q := (gRem_deriv (sub_pos.mpr b)).comp x v
  have r := (p.add q).sub ((hasDerivAt_id' x).pow 2)
  convert r using 1
  ring

private lemma twin_ge {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : 0 ≤ twin x := by
  rcases b.eq_or_lt with e|b
  · have l := log_mid (show (1:ℝ) ≤ 2 by norm_num)
    rw [e]
    norm_num [twin,gRem]
    linarith only [l]
  have p : MonotoneOn twin (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun y hy => (twin_deriv hy.1 hy.2).continuousAt.continuousWithinAt
    · intro y hy
      have h : y ∈ Set.Ico (0:ℝ) 1 := interior_subset hy
      exact (twin_deriv h.1 h.2).differentiableAt.differentiableWithinAt
    intro y hy
    have h : y ∈ Set.Ico (0:ℝ) 1 := interior_subset hy
    have u : 0 < 1+y := by linarith only [h.1]
    have v : 0 < 1-y := sub_pos.mpr h.2
    have j : 1 ≤ (1+y)/(1-y) := (one_le_div v).mpr (by linarith only [h.1])
    have t := log_mid j
    rw [log_div u.ne' v.ne'] at t
    rw [(twin_deriv h.1 h.2).deriv]
    field_simp at t
    linarith only [t]
  have g := p ⟨le_rfl,zero_lt_one⟩ ⟨a,b⟩ a
  simpa [twin] using g

def giniCoeff (q : ℝ) := 2 * log q / (3 * (q-1))

lemma gRem_binary {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (s : x+y=2) :
    giniCoeff 2 * ((x-1)^2 + (y-1)^2) ≤ gRem x + gRem y := by
  have t : (x-1)^2 ≤ gRem x + gRem y := by
    by_cases h : 1 ≤ x
    · have f := twin_ge (x:=x-1) (by linarith) (by linarith)
      rw [twin,show 1+(x-1)=x by ring,show 1-(x-1)=y by linarith] at f
      exact sub_nonneg.mp f
    · have f := twin_ge (x:=1-x) (by linarith) (by linarith)
      rw [twin,show 1+(1-x)=y by linarith,show 1-(1-x)=x by ring] at f
      linarith only [f]
  have p := gRem_large (show (1:ℝ) ≤ 2 by norm_num)
  unfold gRem at p
  have k : giniCoeff 2 ≤ 1/2 := by unfold giniCoeff; norm_num; linarith
  have id : (y-1)^2 = (x-1)^2 := by rw [show y=2-x by linarith]; ring
  rw [id]
  apply le_trans _ t
  apply (mul_le_mul_of_nonneg_right k (by positivity)).trans
  linarith

lemma log_coeff {q : ℝ} (h : 3 ≤ q) : 3*(q-1) ≤ 2*q*log q := by
  have t := log_mid (show 1 ≤ q by linarith)
  have a := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*q by linarith)
  have b := mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ q-1 by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < q+1 by linarith)
  linarith only [a,b]

lemma tail_mix {q u v : ℝ} (h : 3 ≤ q) (p : u ≤ (q-1)*v) (a : 0 ≤ u+v) :
    giniCoeff q * (u+v) ≤ tailRatio q * u + v/2 := by
  have h1 : 1 < q := by linarith
  have hq : 0 < q := by linarith
  have hq1 : 0 < q-1 := sub_pos.mpr h1
  have m : giniCoeff q ≤ ((q-1)*tailRatio q + 1/2)/q := by
    unfold giniCoeff tailRatio gRem
    field_simp
    linarith only [log_coeff h]
  apply (mul_le_mul_of_nonneg_right m a).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  have t := mul_nonneg (sub_nonneg.mpr (tailRatio_le h1)) (sub_nonneg.mpr p)
  linarith only [t]

end ExactStorage
end
