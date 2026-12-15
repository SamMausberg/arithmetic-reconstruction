import Arithmetic.Bases.RepeatedPoints.RotaFullLabel

/-! Margins for sampling the buffer labels. The common sampling probability
is L⁶/k. It supplies more than the required number of candidates in every
row, while using only a small fraction of the occurrences of any heavy point. -/

noncomputable section
namespace Rota.Full.Pick
variable {n d L h k m : ℕ}

def chance (L k : ℕ) : ℝ := (L:ℝ)^6/k

lemma chance_nonneg (L k : ℕ) : 0 ≤ chance L k := by unfold chance; positivity

lemma chance_tiny (P : Params n d L h k m) :
    8*10^7 * chance L k ≤ 1 := by
  have h : (8:ℝ)*10^7 ≤ L := by linarith only [P.Lcast]
  unfold chance
  rw [← mul_div_assoc,div_le_iff₀ P.rkp,one_mul]
  calc
    _ ≤ (L:ℝ)*L^6 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (L:ℝ)^7 := by ring
    _ ≤ _ := P.rlp (by decide)

lemma chance_small (P : Params n d L h k m) :
    3*(L:ℝ)^150 * chance L k ≤ 1 := by
  unfold chance
  rw [← mul_div_assoc,div_le_iff₀ P.rkp,one_mul,mul_assoc,← pow_add]
  change 3*(L:ℝ)^156 ≤ k
  linarith only [P.Lr (q:=156) (by decide),show (0:ℝ) ≤ (L:ℝ)^156 by positivity]

lemma chance_le (P : Params n d L h k m) : chance L k ≤ 1 := by
  linarith only [chance_tiny P]

lemma err_low (P : Params n d L h k m) :
    (n:ℝ)/k^10 ≤ (n:ℝ)/k^4 :=
  div_le_div_of_nonneg_left P.rnp.le (by have := P.rkp; positivity)
    (pow_le_pow_right₀ P.rk1 (by decide))

lemma enough_buffer (P : Params n d L h k m) {a b x : ℕ} (ha : n ≤ L^5*a)
    (hb : k*b ≤ 2*n)
    (hx : |(x:ℝ) - (a:ℝ)*chance L k| ≤ (n:ℝ)/k^10) : b ≤ x := by
  have h₁ : 3*n ≤ a*L^6 := by
    calc
      _ ≤ 3*(L^5*a) := Nat.mul_le_mul_left _ ha
      _ ≤ L*(L^5*a) := Nat.mul_le_mul_right _ (by have := P.Llo; omega)
      _ = _ := by ring
  have h₂ : 3*((n:ℝ)/k) ≤ (a:ℝ)*chance L k := by
    unfold chance
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) P.rkp.le
  have h₃ : (b:ℝ) ≤ 2*((n:ℝ)/k) := by
    rw [← mul_div_assoc,le_div_iff₀ P.rkp,mul_comm (b:ℝ)]
    exact_mod_cast hb
  have h₄ : (n:ℝ)/k^10 ≤ (n:ℝ)/k := div_le_div_of_nonneg_left P.rnp.le P.rkp
    (by simpa using pow_le_pow_right₀ P.rk1 (by decide : (1:ℕ) ≤ 10))
  have h : (b:ℝ) ≤ x := by linarith only [h₂,h₃,h₄,(abs_le.mp hx).1]
  exact_mod_cast h

lemma active_cost (P : Params n d L h k m) :
    (L:ℝ)*m ≤ (n:ℝ)/k^4 := by
  have hk := P.rkp
  rw [le_div_iff₀ (by positivity)]
  have hu : L*m*k^4 ≤ n := by
    calc
      _ ≤ k*m*k^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ P.Lk)
      _ = k^5*m := by ring
      _ ≤ _ := by rw [← P.active]; exact Nat.mul_div_le _ _
  exact_mod_cast hu

lemma chance_lower (P : Params n d L h k m) : 1/(k:ℝ) ≤ chance L k :=
  div_le_div_of_nonneg_right (one_le_pow₀ P.rL1) P.rkp.le

lemma sparse_bound (P : Params n d L h k m) {a x y : ℕ} (ha : n ≤ k^2*a)
    (hx : |(x:ℝ) - (a:ℝ)*chance L k| ≤ (n:ℝ)/k^10)
    (hy : (y:ℝ) ≤ (L:ℝ)*m + x) : L^150*y ≤ a := by
  have hk := P.rkp
  have hu : (n:ℝ)/k^4 ≤ (a:ℝ)*chance L k := by
    calc
      _ ≤ ((k:ℝ)^2*a)/k^4 := div_le_div_of_nonneg_right
        (by exact_mod_cast ha) (by positivity)
      _ = (a:ℝ)/(k:ℝ)^2 := by field_simp
      _ ≤ (a:ℝ)/k := div_le_div_of_nonneg_left (by positivity) hk
        (by simpa using pow_le_pow_right₀ P.rk1 (by decide : (1:ℕ) ≤ 2))
      _ ≤ _ := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left (chance_lower P) (by positivity)
  have hb : (y:ℝ) ≤ 3*((a:ℝ)*chance L k) := by
    linarith only [hy,(abs_le.mp hx).2,active_cost P,err_low P,hu]
  have h : (L:ℝ)^150*y ≤ a := by
    calc
      _ ≤ (L:ℝ)^150*(3*((a:ℝ)*chance L k)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (a:ℝ)*(3*L^150*chance L k) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (chance_small P)
  exact_mod_cast h

lemma light_bound (P : Params n d L h k m) {b a x y : ℕ}
    (hb : n ≤ 2*k*b) (ha : k*a ≤ 2*n)
    (hx : |(x:ℝ) - (a:ℝ)*chance L k| ≤ (n:ℝ)/k^10)
    (hy : (y:ℝ) ≤ (L:ℝ)*m + x) : 10^7*y ≤ b := by
  have hk := P.rkp
  have hu : (n:ℝ)/k^4 ≤ ((n:ℝ)/k)*chance L k := by
    calc
      _ ≤ (n:ℝ)/k^2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ P.rk1 (by decide))
      _ = ((n:ℝ)/k)*(1/k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (chance_lower P) (by positivity)
  have ha' : (a:ℝ) ≤ 2*((n:ℝ)/k) := by
    rw [← mul_div_assoc,le_div_iff₀ hk,mul_comm (a:ℝ)]
    exact_mod_cast ha
  have hv : (y:ℝ) ≤ 4*((n:ℝ)/k)*chance L k := by
    linarith only [hy,(abs_le.mp hx).2,active_cost P,err_low P,hu,
      mul_le_mul_of_nonneg_right ha' (chance_nonneg L k)]
  have h : 10^7*(y:ℝ) ≤ b := by
    calc
      _ ≤ 10^7*(4*((n:ℝ)/k)*chance L k) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ((n:ℝ)/(2*k))*(8*10^7*chance L k) := by ring
      _ ≤ (n:ℝ)/(2*k) := mul_le_of_le_one_right (by positivity) (chance_tiny P)
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity),mul_comm (b:ℝ)]
        exact_mod_cast hb
  exact_mod_cast h

lemma small_point_bound (P : Params n d L h k m) {b a : ℕ}
    (hb : n ≤ 2*k*b) (ha : k^2*a ≤ n) : 10^7*a ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by have := P.kpos; positivity)
  calc
    _ = (2*10^7)*k*a := by ring
    _ ≤ k*k*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by have := P.Lbig.trans P.Lk; omega))
    _ = k^2*a := by ring
    _ ≤ _ := ha.trans hb

lemma fixed_fit (P : Params n d L h k m) {a b : ℕ}
    (ha : k^20*a ≤ 2*n) (hb : n ≤ 2*k*b) : a ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by have := P.kpos; positivity)
  have hu : 4*k ≤ k^20 := by
    calc
      _ ≤ k*k := Nat.mul_le_mul_right _ (by have := P.kbig; omega)
      _ = k^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right P.kpos (by decide)
  nlinarith only [Nat.mul_le_mul_right a hu,ha,hb]

lemma pair_left (P : Params n d L h k m) {a b q : ℕ}
    (ha : n ≤ L^5*a) (hq : k*q ≤ 2*n) (hb : a ≤ b+q) : n ≤ L^6*b := by
  have hh : 4*L^5*q ≤ 2*n :=
    (Nat.mul_le_mul_right _ (by have := P.clo (q:=5) (by decide); omega : 4*L^5 ≤ k)).trans hq
  have hu := Nat.mul_le_mul_left (L^5) hb
  calc
    _ ≤ 2*L^5*b := by nlinarith only [ha,hh,hu]
    _ ≤ L*L^5*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := P.Llo; omega))
    _ = _ := by ring

end Rota.Full.Pick
