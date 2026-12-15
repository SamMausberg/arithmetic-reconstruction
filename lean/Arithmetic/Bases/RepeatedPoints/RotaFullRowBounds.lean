import Arithmetic.Bases.RepeatedPoints.RotaFullScale
import Mathlib.Tactic.FieldSimp

/-! Comparing the row-sampling error with the three required margins. -/

noncomputable section
namespace Rota.Full.RowSelection

variable {n d L h k m : ℕ}

lemma active_lower (P : Params n d L h k m) : n ≤ 2 * k^5 * m := by
  have hm := Nat.mod_add_div n (k^5)
  have ht := Nat.mod_lt n (show 0 < k^5 by have := P.kpos; positivity)
  have hl := P.cko (q:=5) (by decide)
  rw [← P.active, mul_assoc]
  omega

lemma few_bound (P : Params n d L h k m) {s a x : ℕ}
    (hs : s ≤ n/k+1) (ha : n ≤ k^2 * a)
    (hx : |(x:ℝ) - (s:ℝ)/n*a| ≤ (n:ℝ)/k^10) : k*x ≤ 2*a := by
  have hn := P.rnp
  have hk := P.rkp
  have hs' : 2*k*s ≤ 3*n := by
    have h₁ := Nat.mul_le_mul_left k hs
    rw [Nat.mul_add, Nat.mul_one] at h₁
    have h₂ := P.cko (q:=1) (by decide)
    rw [pow_one] at h₂
    have h₃ := Nat.mul_div_le n k
    rw [mul_assoc]
    omega
  have h₁ : 2*(k:ℝ)*((s:ℝ)/n*a) ≤ 3*a := by
    rw [← mul_assoc, ← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hn]
    exact_mod_cast hs'
  have h₂ : 2*k*n ≤ a*k^10 := by
    calc
      _ ≤ 2*k*(k^2*a) := Nat.mul_le_mul_left _ ha
      _ = a*(2*k^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        calc
          _ ≤ k*k^3 := Nat.mul_le_mul_right _ (by have := P.kbig; omega)
          _ = k^4 := by ring
          _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide))
  have he : 2*(k:ℝ)*((n:ℝ)/k^10) ≤ a := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast h₂
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hx).2
    (show 0 ≤ 2*(k:ℝ) by positivity)
  have h : (k:ℝ)*x ≤ 2*a := by linarith only [hu,he,h₁]
  exact_mod_cast h

lemma many_bound (P : Params n d L h k m) {a x : ℕ} (ha : n ≤ k^2 * a)
    (hx : |(x:ℝ) - (m:ℝ)/n*a| ≤ (n:ℝ)/k^10) : a*m ≤ 2*n*x := by
  have hn := P.rnp
  have hk := P.rkp
  have h₀ : 2*n*n ≤ a*m*k^10 := by
    calc
      _ ≤ 2*(k^2*a)*(2*k^5*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (active_lower P)
      _ = a*m*(4*k^7) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        calc
          _ ≤ k*k^7 := Nat.mul_le_mul_right _ (by have := P.kbig; omega)
          _ = k^8 := by ring
          _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide))
  have he : 2*(n:ℝ)*((n:ℝ)/k^10) ≤ (a:ℝ)*m := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast h₀
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hx).1
    (show 0 ≤ 2*(n:ℝ) by positivity)
  have hh : 2*(n:ℝ)*((m:ℝ)/n*a) = 2*(a:ℝ)*m := by field_simp
  have h : (a:ℝ)*m ≤ 2*(n:ℝ)*x := by linarith only [hl,he,hh]
  exact_mod_cast h

lemma spread_bound (P : Params n d L h k m) {x y : ℕ}
    (hy : n^2 ≤ 10^120*y)
    (hx : |(x:ℝ)/n - (m:ℝ)/n*((y:ℝ)/n)| ≤ (n:ℝ)/k^10) :
    m*n ≤ (2*10^120)*x := by
  have hn := P.rnp
  have hk := P.rkp
  have h₀ : (2*10^120)*n ≤ m*k^10 := by
    calc
      _ ≤ (2*10^120)*(2*k^5*m) := Nat.mul_le_mul_left _ (active_lower P)
      _ = m*(4*10^120*k^5) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        calc
          _ ≤ k*k^5 := Nat.mul_le_mul_right _ (by have := P.Lbig.trans P.Lk; omega)
          _ = k^6 := by ring
          _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide))
  have he : (n:ℝ)/k^10 ≤ m/(2*10^120) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
    exact_mod_cast h₀
  have hy' : (n:ℝ)^2 ≤ 10^120*y := by exact_mod_cast hy
  have h₁ : (m:ℝ)/10^120 ≤ (m:ℝ)/n*((y:ℝ)/n) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy' (show 0 ≤ (m:ℝ) by positivity)]
  have hl : (m:ℝ)/(2*10^120) ≤ (x:ℝ)/n := by
    linarith only [he,h₁,(abs_le.mp hx).1]
  rw [div_le_div_iff₀ (by positivity) hn, mul_comm (x:ℝ)] at hl
  exact_mod_cast hl

end Rota.Full.RowSelection
