import Arithmetic.Bases.LabelledGirth.RotaGirthTails
import Arithmetic.Bases.LabelledGirth.RotaGirthCode

/-! Integer rounding of the planting and cut parameters. -/
noncomputable section
open Real
namespace Rota.Girth

variable {n d a b p s₀ : ℕ} {x y : ℝ}

lemma reserve_choice (w : Scale n d a x y) :
    ∃ p : ℕ, 0 < p ∧ a*d*p ≤ n^2 ∧ (n:ℝ)^2 ≤ 2*a*d*p := by
  have ha : 0 < a := by exact_mod_cast w.a_pos
  have hd : 0 < d := by exact_mod_cast w.d_pos
  have hn : 5 ≤ n := by exact_mod_cast w.ample.1
  have h : 100*a*d ≤ n := by exact_mod_cast w.big
  have hr : a*d ≤ n^2 := by nlinarith
  let p := n^2 / (a*d)
  have hp : 1 ≤ p := (Nat.le_div_iff_mul_le (by positivity : 0 < a*d)).mpr (by simpa using hr)
  refine ⟨p,hp,Nat.mul_div_le _ _,?_⟩
  have hlt : n^2 < p*(a*d)+a*d := Nat.lt_div_mul_add (by positivity)
  have hmul := Nat.mul_le_mul_left (a*d) hp
  have h' : n^2 ≤ 2*a*d*p := by nlinarith
  exact_mod_cast h'

lemma cutoff_choice (w : Scale n d a x y) :
    ∃ s : ℕ, 0 < s ∧ a*s ≤ (2*a+40)*d*n ∧ (2*a+40)*d*n < a*(s+1) := by
  have ha : 0 < a := by exact_mod_cast w.a_pos
  have hd : 0 < d := by exact_mod_cast w.d_pos
  have hn : 0 < n := by exact_mod_cast w.n_pos
  let s := (2*a+40)*d*n/a
  have h : a ≤ (2*a+40)*d*n :=
    le_trans (show a ≤ 2*a+40 by omega) <|
      le_trans (Nat.le_mul_of_pos_right _ hd) (Nat.le_mul_of_pos_right _ hn)
  refine ⟨s, (Nat.le_div_iff_mul_le ha).mpr (by simpa using h),Nat.mul_div_le _ _,?_⟩
  exact (Nat.div_lt_iff_lt_mul ha).mp (show s < s+1 by omega) |>.trans_eq (Nat.mul_comm _ _)

lemma sample_choice (w : Scale n d a x y) : ∃ b : ℕ, 0 < b ∧ y ≤ b ∧ (b:ℝ) ≤ 2*y^2 := by
  have h := Nat.le_ceil y
  have h' : 0 < (⌈y⌉₊ : ℝ) := w.y_pos.trans_le h
  refine ⟨⌈y⌉₊, by exact_mod_cast h', h, ?_⟩
  nlinarith [Nat.ceil_lt_add_one w.y_pos.le, w.y_one]

lemma small_tail (w : Scale n d a x y)
    (hp : (n:ℝ)^2 ≤ 2*a*d*p) (hp0 : 0 < p)
    (hb : (b:ℝ) ≤ 2*y^2) (hb0 : 0 < b) (hs : (s₀:ℝ) ≤ 3*d*n) :
    (n:ℝ) * familySize n d p s₀ * exp (-(p:ℝ)/(n*a*b:ℝ)) < 1/4 := by
  apply exp_decay w.ample.1 w.hn (family_exp_small w s₀ p)
  have hc := w.cut_coverage hp (by positivity) (Nat.cast_nonneg s₀) _ (charge_mul s₀ p)
  have hu := w.small_cost hp hb (by positivity) hs _ hc
  rw [neg_div]
  linarith [w.x_big]

lemma large_tail (w : Scale n d a x y)
    (hp : (n:ℝ)^2 ≤ 2*a*d*p) (hp0 : 0 < p) (hb : y ≤ b)
    (hc : (2*a+40)*d*n < a*(s₀+1)) (s : ℕ) (hs : s₀ < s) :
    (n:ℝ) * ↑(n^2) * familySize n d p s *
      exp ((2*exp (x/16)/(b:ℝ) - x/16/a)*s/n) < 1/4 := by
  apply exp_decay w.ample.1 w.hn (family_exp w s p)
  have hu := w.cut_coverage hp (by positivity) (Nat.cast_nonneg s) _ (charge_mul s p)
  have h : 1000*(a:ℝ)*n ≤ s := by
    have ha := w.a_pos
    have hd := w.d_pos
    have hn := w.n_pos
    have h₁ : (2*(a:ℝ)+40)*d*n ≤ a*s := by
      exact_mod_cast (hc.le.trans (Nat.mul_le_mul_left a hs))
    apply le_of_mul_le_mul_left _ ha
    apply le_trans _ h₁
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn.le
    nlinarith [w.hd, w.ha]
  linarith [w.large_cost hb h _ hu,w.x_big]

lemma params_of_scale (w : Scale n d a x y)
    {ε : ℝ} (he : 64 ≤ (a-1:ℝ)*ε) (hdn : (2+ε)*(d:ℝ)^2 ≤ n*x) :
    ∃ b p s₀ t, Params n d a b p s₀ t := by
  obtain ⟨p,hp0,hr,hp⟩ := reserve_choice w
  obtain ⟨s,hs0,hs,hs'⟩ := cutoff_choice w
  obtain ⟨b,hb0,hb,hb'⟩ := sample_choice w
  have hn : 5 ≤ n := by exact_mod_cast w.ample.1
  have hq : threshold n a = (1 - 7/(a:ℝ)) * (n:ℝ)^2 := by simp only [threshold,Nat.cast_pow]
  have hsℝ : (a:ℝ)*s ≤ (2*a+40)*d*n := by exact_mod_cast hs
  obtain ⟨-, hroom,-, hsmall⟩ := w.room_bounds hsℝ hq
  refine ⟨b,p,s,x/16, ?_⟩
  exact ⟨by omega, by exact_mod_cast w.d_pos, by exact_mod_cast w.ha, hb0, hp0, hs0,
    by linarith [w.x_big], by exact_mod_cast w.big, hr, hs, hs', hroom,
    w.intersections (by simp) he hdn hsℝ (by positivity) hq, w.outer,
    small_tail w hp hp0 hb' hb0 hsmall, fun s' hs₁ _ => large_tail w hp hp0 hb hs' s' hs₁⟩

end Rota.Girth
