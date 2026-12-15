import Arithmetic.Bases.RepeatedPoints.RotaFullResidual

/-! Quantitative margins for the first fractional correction. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set

def err (k L : ℕ) : ℝ := 1 / ((k:ℝ)*L^80)

variable {n d L h k m a u b : ℕ} (P : Params n d L h k m)
include P

lemma bad_count (ha : n ≤ k^2*a) (hu : L^150*u ≤ a) (hb : k*b ≤ 2*a) :
    L^140 * (u + b + L*m) ≤ a := by
  have h₁ : 4 * L^140 * u ≤ a := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hu
    have h4 : 4 ≤ L^10 := le_trans (by have := P.Llo; omega : 4 ≤ L)
      (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_right _ h4).trans_eq (by rw [← pow_add])
  have h₂ : 4 * L^140 * b ≤ a := by
    have ht : 8*L^140 ≤ k := le_trans
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 1000)) (P.clo (by decide))
    linarith only [hb,Nat.mul_le_mul_right b ht]
  have h₃ : 4 * L^140 * (L*m) ≤ a := by
    have ht : 4*L^141 ≤ k := le_trans
      (Nat.mul_le_mul_right _ (by decide : 4 ≤ 1000)) (P.clo (by decide))
    have hm : k^5 * m ≤ k^2*a :=
      le_trans (by rw [← P.active]; exact Nat.mul_div_le _ _) ha
    have hu : k^3*m ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 by have := P.kpos; positivity)
      linarith only [hm]
    have hk : k ≤ k^3 := Nat.le_self_pow (by decide) _
    linarith only [Nat.mul_le_mul_right m (ht.trans hk),hu]
  linarith only [h₁,h₂,h₃,Nat.zero_le a]

lemma low_power {q : ℕ} (hq : 1 ≤ q) : (1000:ℝ) ≤ (L:ℝ)^q :=
  P.rL.trans (by simpa using pow_le_pow_right₀ P.rL1 hq)

lemma pair_half (hu : L^140*u ≤ a) (hb : L^140*b ≤ a) :
    (u:ℝ) + b ≤ a/2 := by
  have h₁ : (L:ℝ)^140*u ≤ a := by exact_mod_cast hu
  have h₂ : (L:ℝ)^140*b ≤ a := by exact_mod_cast hb
  have h := low_power P (q:=140) (by decide)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg b),Nat.cast_nonneg (α:=ℝ) a]

lemma error_sum (ha : n ≤ k^2*a) (hb : L^140*b ≤ a) :
    2 + (a:ℝ)*(1/((k:ℝ)*L^200)) + (b:ℝ)*((L:ℝ)^6/k) ≤ tol a k L 120 := by
  have hk := P.rkp
  have hL := P.rLp
  have hn := P.rnp
  have hb' : (L:ℝ)^140*b ≤ a := by exact_mod_cast hb
  have ha' : (n:ℝ) ≤ (k:ℝ)^2*a := by exact_mod_cast ha
  have ha₀ : (k:ℝ)^98 ≤ a := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k^2)
    rw [← pow_add]
    exact le_trans (P.rkp' (by decide)) ha'
  have h2 : 6*(k:ℝ)*L^120 ≤ a := by
    have hv : 6*(L:ℝ)^120 ≤ k := by linarith only [P.Lr (q:=120) (by decide),hk]
    have hsq := (pow_le_pow_right₀ P.rk1 (by decide : 2 ≤ 98)).trans ha₀
    linarith only [hsq, mul_le_mul_of_nonneg_left hv hk.le]
  have haPos : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha₀
  have h1 : 6 ≤ tol a k L 120 := by
    unfold tol
    rw [le_div_iff₀ (by positivity)]
    linarith only [h2]
  have h3 : 3*((a:ℝ)*(1/((k:ℝ)*L^200))) ≤ tol a k L 120 := by
    unfold tol
    field_simp
    linarith only [low_power P (q:=80) (by decide)]
  have h4 : 3*((b:ℝ)*((L:ℝ)^6/k)) ≤ tol a k L 120 := by
    unfold tol
    field_simp
    linarith only [hb',mul_le_mul_of_nonneg_right (low_power P (q:=14) (by decide))
      (show 0 ≤ (L:ℝ)^126 * b by positivity), Nat.cast_nonneg (α:=ℝ) a]
  linarith only [h1,h3,h4]

lemma error_correct (ha : 0 < a) : 8*(L:ℝ)*tol a k L 120 ≤ err k L * ((a:ℝ)/2) := by
  have hk := P.rkp
  have hL := P.rLp
  unfold tol err
  field_simp
  linarith only [low_power P (q:=39) (by decide)]

lemma tol_correct (ha : 0 < a) : tol a k L 120 ≤ err k L * ((a:ℝ)/2) := by
  refine le_trans ?_ (error_correct P ha)
  exact le_mul_of_one_le_left (by unfold tol; positivity) (by linarith only [P.rL])

omit P in
lemma err_nonneg : 0 ≤ err k L := by unfold err; positivity

lemma err_price {v : ℝ} (hv : 1 / ((k:ℝ)*L^3) ≤ v) : 2 * err k L ≤ v/2 := by
  have hL := P.rLp
  have hk := P.rkp
  refine le_trans ?_ (div_le_div_of_nonneg_right hv (by norm_num))
  unfold err
  field_simp
  linarith only [low_power P (q:=77) (by decide)]

lemma balance_error :
    tol n k L 160 + 2 + n*(2 * err k L) ≤ tol n k L 50 := by
  have hL := P.rLp
  have hk := P.rkp
  have hn := P.rnp
  have hA : tol n k L 160 ≤ tol n k L 80 := by
    unfold tol
    exact div_le_div_of_nonneg_left hn.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.rL1 (by decide)) hk.le)
  have hB : 2 ≤ tol n k L 80 := by
    unfold tol
    rw [le_div_iff₀ (by positivity)]
    linarith only [P.Kr (q:=2) (by decide),
      mul_le_mul_of_nonneg_left (P.rlp (q:=80) (by decide)) hk.le,hn]
  have hC : 4 * tol n k L 80 ≤ tol n k L 50 := by
    unfold tol
    field_simp
    linarith only [low_power P (q:=30) (by decide)]
  have hD : n*(2*err k L) = 2*tol n k L 80 := by unfold tol err; ring
  linarith only [hA,hB,hC,hD]

end Rota.Full.Adjust
