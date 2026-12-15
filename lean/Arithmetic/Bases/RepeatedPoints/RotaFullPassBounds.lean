import Arithmetic.Bases.RepeatedPoints.RotaFullDeliveryDef
import Arithmetic.Bases.RepeatedPoints.RotaFullCounts

/-! Quantitative allowances in the two passive rounding steps. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pass

def epsilon (k L : ℕ) : ℝ := 1 / ((k:ℝ)*L^20)
def floorMass (n L : ℕ) : ℝ := (n:ℝ) / L^13

namespace Bounds
variable {n d L h k m : ℕ} (P : Params n d L h k m)
include P

lemma low (r : ℕ) (hr : 1 ≤ r) : (1000:ℝ) ≤ (L:ℝ)^r :=
  P.rL.trans ((pow_one (L:ℝ)).symm.le.trans (pow_le_pow_right₀ P.rL1 hr))

lemma unit : 100*(L:ℝ)/k ≤ 1 := by
  rw [div_le_iff₀ P.rkp,one_mul]
  have h := P.Lr (by decide : 1 < 300)
  rw [pow_one] at h
  linarith only [h,P.rL]

lemma cost : 2 * epsilon k L ≤ 1 / (20*(k:ℝ)) := by
  have hk := P.rkp
  have hl := P.rLp
  unfold epsilon
  field_simp
  linarith only [low P 20 (by decide)]

lemma lift {x y : ℝ} (hx : 1/(10*(k:ℝ)) ≤ x ∧ x ≤ 100*L/k)
    (hy : |y-x| ≤ 2*epsilon k L) :
    1/(20*(k:ℝ)) ≤ y ∧ y ≤ 200*L/k := by
  have hk := P.rkp
  have h₁ : (1:ℝ)/(10*k) = 2*(1/(20*(k:ℝ))) := by ring
  have h₂ : 1/(20*(k:ℝ)) ≤ 100*L/k := by
    field_simp
    linarith only [P.rL]
  have h₃ : 200*(L:ℝ)/k = 2*(100*L/k) := by ring
  obtain ⟨h₄,h₅⟩ := abs_le.mp (hy.trans (cost P))
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hx.1,hx.2]

lemma error : tol n k L 50 + (n:ℝ)/k^10 ≤ epsilon k L * floorMass n L := by
  have hk := P.rkp
  have hl := P.rLp
  have h₁ : 2*(L:ℝ)^33 ≤ (L:ℝ)^50 := by
    rw [show (L:ℝ)^50 = (L:ℝ)^17 * L^33 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [low P 17 (by decide)]) (by positivity)
  have h₂ : 2*(L:ℝ)^33 ≤ (k:ℝ)^9 := by
    refine le_trans ?_ (pow_le_pow_right₀ P.rk1 (by decide : 1 ≤ 9))
    rw [pow_one]
    linarith only [P.Lr (by decide : 33 < 300),show (0:ℝ) ≤ (L:ℝ)^33 from by positivity]
  unfold tol epsilon floorMass
  calc
    _ ≤ (n:ℝ)/(k*(2*(L:ℝ)^33)) + (n:ℝ)/(k*(2*(L:ℝ)^33)) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h₁ hk.le)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((mul_le_mul_of_nonneg_left h₂ hk.le).trans_eq (by ring))
    _ = _ := by field_simp; ring

lemma enough {u a : ℝ} (hu : (n:ℝ) ≤ L^6 * u)
    (ha : u*(1 / (L:ℝ)^6) ≤ a + (n:ℝ)/k^10) : floorMass n L ≤ a := by
  have hk := P.rkp
  have hl := P.rLp
  have h₀ : 2*(L:ℝ)^12 ≤ (k:ℝ)^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ P.rk1 (by decide : 1 ≤ 10))
    rw [pow_one]
    linarith only [P.Lr (by decide : 12 < 300),show (0:ℝ) ≤ (L:ℝ)^12 from by positivity]
  have he : (n:ℝ)/k^10 ≤ (n:ℝ)/(2*L^12) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h₀
  have hf : floorMass n L ≤ (n:ℝ)/(2*L^12) := by
    unfold floorMass
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ L by linarith only [P.rL])
      (show 0 ≤ (L:ℝ)^12 by positivity)).trans_eq (by ring)
  have hb : 2*((n:ℝ)/(2*L^12)) ≤ u*(1/(L:ℝ)^6) := by
    field_simp
    linarith only [hu]
  linarith only [he,hf,hb,ha]

lemma room {a b : ℕ} (hb : b ≤ n/k+1)
    (ha : floorMass n L * (1/(20*(k:ℝ))) ≤ (a:ℝ)) :
    b ≤ L^20*a := by
  have hk := P.rkp
  have hl := P.rLp
  have hh : (k:ℝ)*b ≤ 2*n := by exact_mod_cast P.size_le hb
  have h₁ : (40:ℝ) ≤ (L:ℝ)^7 := by linarith only [low P 7 (by decide)]
  have h₂ : (b:ℝ) ≤ (L:ℝ)^20 * (floorMass n L * (1/(20*(k:ℝ)))) := by
    unfold floorMass
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h₂.trans (mul_le_mul_of_nonneg_left ha (by positivity))

lemma light {b c : ℕ} {a : ℝ} (hb : n/k ≤ b) (ha : (L:ℝ)^2*a ≤ 3*n)
    (hc : (c:ℝ) ≤ a*(200*L/k) + (n:ℝ)/k^10) :
    10^7*c ≤ b := by
  have hk := P.rkp
  have hl := P.rLp
  have h₁ : (n:ℝ) ≤ 2*k*b := by
    exact_mod_cast P.floor.trans (Nat.mul_le_mul_left _ hb)
  have h₂ : (L:ℝ)*k * (a*(200*L/k)) ≤ 600*n := by
    field_simp
    linarith only [ha]
  have h₃ : (L:ℝ)*k * ((n:ℝ)/k^10) ≤ n := by
    have hlo : (L:ℝ) ≤ (k:ℝ)^9 := by
      exact (show (L:ℝ) ≤ k by exact_mod_cast P.Lk).trans
        ((pow_one (k:ℝ)).symm.le.trans (pow_le_pow_right₀ P.rk1 (by decide)))
    field_simp
    exact mul_le_mul_of_nonneg_right hlo (by positivity)
  have h₄ : (L:ℝ)*k*c ≤ 601*n := by
    have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ (L:ℝ)*k by positivity)
    rw [mul_add] at hh
    linarith only [hh,h₂,h₃]
  have h₅ : 1202*(10:ℝ)^7 ≤ L := by linarith only [P.Lcast]
  have he : 10^7 * (c:ℝ) ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < 1202*(k:ℝ) by positivity)
    linarith only [h₁,h₄,mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (k:ℝ)*c by positivity)]
  exact_mod_cast he

end Bounds
end Rota.Full.Pass
