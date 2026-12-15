import Arithmetic.Bases.LabelledGirth.RotaGirthScale

/-! Curvature estimate for (d+1) successive hyperplane intersections. -/
noncomputable section
open Real
namespace Rota.Girth

lemma binomial_lower {q s : ℝ} (hq : s < q) (hs : 0 ≤ s) (k : ℕ) :
    exp (-(k * s / (q-s))) ≤ (1-s/q)^k := by
  have hq0 : 0 < q := by linarith
  have hd : 0 < q-s := by linarith
  have hz : 0 < 1-s/q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hh : -(s/(q-s)) ≤ log (1-s/q) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [log_inv] at h
    have he : (1-s/q)⁻¹ - 1 = s/(q-s) := by
      rw [show 1 - s/q = (q-s)/q by field_simp]
      field_simp
      ring
    linarith
  rw [← exp_log hz, ← exp_nat_mul]
  apply exp_le_exp.mpr
  convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k) using 1
  ring

namespace Scale
variable {n d a x y s q : ℝ} (w : Scale n d a x y)
include w

lemma room_bounds (hs : a*s ≤ (2*a+40)*d*n) (hq : q = (1-7/a)*n^2) :
    (a-8)*n^2 ≤ a*(q-s) ∧ s < q ∧ n^2 ≤ 2*q ∧ s ≤ 3*d*n := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hd := w.d_pos
  have hqa : a*q = (a-7)*n^2 := by rw [hq]; field_simp
  have hsd : s ≤ 3*d*n := by
    apply le_of_mul_le_mul_left _ ha
    calc a*s ≤ (2*a+40)*d*n := hs
         _ ≤ 3*a*d*n := by
           apply mul_le_mul_of_nonneg_right _ hn.le
           apply mul_le_mul_of_nonneg_right _ hd.le
           linarith [w.ha]
         _ = a*(3*d*n) := by ring
  have h₁ : a*s ≤ n^2 := by
    calc a*s ≤ a*(3*d*n) := mul_le_mul_of_nonneg_left hsd ha.le
         _ = 3*a*d*n := by ring
         _ ≤ n*n := mul_le_mul_of_nonneg_right
           (by linarith [w.big,mul_pos ha hd]) hn.le
         _ = n^2 := by ring
  have hh : (a-8)*n^2 ≤ a*(q-s) := by linarith
  have h₂ : 0 < (a-8)*n^2 := mul_pos (by linarith [w.ha]) (by positivity)
  have hsq : s < q := sub_pos.mp <|
    pos_of_mul_pos_right (h₂.trans_le hh) ha.le
  refine ⟨hh, hsq, ?_, hsd⟩
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_nonneg (show 0 ≤ a-14 by linarith [w.ha]) (sq_nonneg n)]

lemma intersection_cost {ε : ℝ} (he : 64 ≤ (a-1)*ε)
    (hdn : (2+ε)*d^2 ≤ n*x) (hs : a*s ≤ (2*a+40)*d*n)
    (hq : q = (1-7/a)*n^2) :
    (d+1)*s/(q-s) ≤ x - x/a := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hd := w.d_pos
  have hx : 0 < x := by linarith [w.x_big]
  have h1 : 0 < a - 1 := by linarith [w.ha]
  have h8 : 0 < a - 8 := by linarith [w.ha]
  obtain ⟨h,hsq,-,-⟩ := w.room_bounds hs hq
  have hnum : (d+1)*(2*a+40) ≤ d*(2*a+41) := by linarith [w.ha,w.hd]
  have hnum' : a*(2*a+41) ≤ (a-1)*(a-8)*(2+ε) := by
    linarith [mul_le_mul_of_nonneg_right he h8.le, w.ha]
  apply (div_le_iff₀ (sub_pos.mpr hsq)).mpr
  apply le_of_mul_le_mul_left _ (mul_pos ha ha)
  calc
    a*a*((d+1)*s) = a*(d+1)*(a*s) := by ring
    _ ≤ a*(d+1)*((2*a+40)*d*n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = a*((d+1)*(2*a+40))*(d*n) := by ring
    _ ≤ a*(d*(2*a+41))*(d*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum ha.le) (by positivity)
    _ = (a*(2*a+41))*(d^2*n) := by ring
    _ ≤ ((a-1)*(a-8)*(2+ε))*(d^2*n) := mul_le_mul_of_nonneg_right hnum' (by positivity)
    _ = ((a-1)*(a-8))*((2+ε)*d^2)*n := by ring
    _ ≤ ((a-1)*(a-8))*(n*x)*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (by positivity)) hn.le
    _ = ((a-1)*x)*((a-8)*n^2) := by ring
    _ ≤ ((a-1)*x)*(a*(q-s)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = a*a*((x-x/a)*(q-s)) := by field_simp

lemma intersections {ε : ℝ} {k : ℕ} (hk : ↑k = d+1) (he : 64 ≤ (a-1)*ε)
    (hdn : (2+ε)*d^2 ≤ n*x) (hs : a*s ≤ (2*a+40)*d*n)
    (hs0 : 0 ≤ s) (hq : q = (1-7/a)*n^2) :
    2*n ≤ q * (1-s/q)^k := by
  obtain ⟨-,hsq,hq',-⟩ := w.room_bounds hs hq
  have hn := w.n_pos
  have ha := w.a_pos
  have hx : 4 ≤ exp (x/a) := by
    have he' : 4 ≤ x/a := (le_div_iff₀ ha).mpr (by linarith [w.hx])
    linarith [add_one_le_exp (x/a)]
  have h : exp (x/a - x) ≤ (1-s/q)^k := by
    apply le_trans _ (binomial_lower hsq hs0 k)
    rw [hk, exp_le_exp]
    linarith [w.intersection_cost he hdn hs hq]
  calc 2*n = n^2/2*(4/n) := by field_simp; ring
       _ ≤ q * (exp (x/a) / n) := mul_le_mul (by linarith)
         (div_le_div_of_nonneg_right hx hn.le) (by positivity) (by linarith)
       _ = q * exp (x/a-x) := by rw [exp_sub, w.hn]
       _ ≤ _ := mul_le_mul_of_nonneg_left h (by linarith)

end Scale
end Rota.Girth
