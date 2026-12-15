import Arithmetic.Bases.LabelledGirth.RotaGirthJensen

/-! Uniform exponential tail bounds, with constants made explicit. -/
noncomputable section
open Real
namespace Rota.Girth

variable {n d a b p s x y : ℝ}

lemma exp_decay (hn : 5 ≤ n) (he : exp x = n) {A w u : ℝ}
    (hA : A ≤ exp w) (hu : w + u ≤ -x) : A * exp u < 1/4 := by
  calc A * exp u ≤ exp w * exp u :=
        mul_le_mul_of_nonneg_right hA (exp_pos _).le
       _ = exp (w+u) := (exp_add _ _).symm
       _ ≤ exp (-x) := exp_le_exp.mpr hu
       _ < _ := by
         rw [exp_neg,he,inv_eq_one_div]
         exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

namespace Scale
variable (w : Scale n d a x y)
include w

lemma outer : 2*n*exp (-n/(4*a)) < 1/4 := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hx : 0 < x := by linarith [w.x_big]
  apply exp_decay w.ample.1 w.hn (w := x+x)
  · rw [exp_add,w.hn]
    nlinarith [w.ample.1]
  · rw [neg_div]
    have h : 3*x ≤ n/(4*a) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [w.n_big, mul_pos ha hx])
    linarith

lemma cut_coverage (hp : n^2 ≤ 2*a*d*p) (hp0 : 0 < p) (hs : 0 ≤ s)
    (u : ℝ) (hup : u*p ≤ s+p) :
    u ≤ 1 + 2*a*d*s/(n^2) := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hd := w.d_pos
  have h : u ≤ 1 + s/p := by
    have : u-1 ≤ s/p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  apply h.trans
  apply add_le_add_left
  rw [div_le_div_iff₀ hp0 (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hp hs]

lemma small_cost (hp : n^2 ≤ 2*a*d*p)
    (hb : b ≤ 2*y^2) (hb0 : 0 < b) (hs : s ≤ 3*d*n)
    (u : ℝ) (hu : u ≤ 1 + 2*a*d*s/(n^2)) :
    (8 + 6*u)*x ≤ p/(n*a*b) := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hd := w.d_pos
  have hy := w.y_pos
  have hx : 0 < x := by linarith [w.x_big]
  have hub : u ≤ 1 + 6*a*x := by
    apply hu.trans
    apply add_le_add_left
    rw [div_le_iff₀ (by positivity : 0 < n^2)]
    calc 2*a*d*s ≤ 2*a*d*(3*d*n) := mul_le_mul_of_nonneg_left hs (by positivity)
         _ = 6*a*(d^2)*n := by ring
         _ ≤ 6*a*(n*x)*n := by gcongr; exact w.cost
         _ = _ := by ring
  have h₁ : (8 + 6*u)*x ≤ 50*a*x*x := by
    apply mul_le_mul_of_nonneg_right _ hx.le
    nlinarith [w.ha, w.x_big]
  apply h₁.trans
  rw [le_div_iff₀ (by positivity : 0 < n*a*b)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*d by positivity)
  calc 2*a*d*(50*a*x*x*(n*a*b)) = 100*a^3*x^2*d*b*n := by ring
       _ ≤ 100*a^3*x^2*(y^9)*(2*y^2)*n := by
         gcongr
         exact w.d_le
       _ = (200*a)*a*a*x*x*y^11*n := by ring
       _ ≤ y*y*y*y*y*y^11*n := by
         have hax : a ≤ y := by linarith [w.y_large]
         have hxx := w.y_big
         have hc : 200*a ≤ y := by linarith [w.y_large]
         gcongr
       _ = y^16*n := by ring
       _ = n^2 := by rw [w.y_pow]; ring
       _ ≤ _ := hp

lemma large_cost (hb : y ≤ b) (hs : 1000*a*n ≤ s)
    (u : ℝ) (hu : u ≤ 1 + 2*a*d*s/(n^2)) :
    (8 + 6*u)*x + (2*exp (x/16)/b - (x/16)/a)*s/n ≤ 0 := by
  have hn := w.n_pos
  have ha := w.a_pos
  have hd := w.d_pos
  have hb0 := w.y_pos.trans_le hb
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hx : 0 < x := by linarith [w.x_big]
  have hc : 2*exp (x/16)/b - (x/16)/a ≤ - (x/(32*a)) := by
    have h : 2*exp (x/16)/b ≤ 2 := (div_le_iff₀ hb0).mpr (by rw [← w.hy]; linarith)
    linarith [show 2 - x/16/a ≤ -(x/(32*a)) by
      field_simp; linarith [w.hx]]
  have hu' : 8 + 6*u ≤ s/(32*a*n) := by
    have h₁ : 14 ≤ s/(64*a*n) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [mul_pos ha hn])
    have h₂ : 12*a*d*s/n^2 ≤ s/(64*a*n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : 768*a^2*d ≤ n := by linarith [w.spread, mul_pos (sq_pos_of_pos ha) hd]
      linarith [mul_le_mul_of_nonneg_right h (mul_pos hs0 hn).le]
    calc 8+6*u ≤ 8+6*(1 + 2*a*d*s/n^2) := by linarith
         _ = 14 + 12*a*d*s/n^2 := by ring
         _ ≤ s/(64*a*n) + s/(64*a*n) := add_le_add h₁ h₂
         _ = _ := by ring
  calc
    _ ≤ s/(32*a*n)*x + -(x/(32*a))*s/n := by
      apply add_le_add (mul_le_mul_of_nonneg_right hu' hx.le)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs0.le) hn.le
    _ = 0 := by ring

end Scale
end Rota.Girth
