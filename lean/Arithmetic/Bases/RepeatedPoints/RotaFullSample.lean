import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp

/-!
# Concentration for finite laws

We bound the exponential moment of a centered variable in the unit interval
by applying the second-order estimate for the exponential. Independence
turns the resulting one-variable estimates into a product. This gives a
simultaneous selection theorem for tests supported on arbitrary subsets.
-/

noncomputable section
open scoped Classical
open Finset Rota.Girth
namespace Rota.Full

variable {Ω : Type*} [Fintype Ω]

lemma exp_linear_bound {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    Real.exp (t * x) ≤ t * x + (1 + t ^ 2) := by
  have h : |t*x| ≤ |t| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hx (abs_nonneg t)
  have h₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans ht))).2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at h₂
  linarith only [h₁, h₂]

lemma centered_exp_bound (μ : Law Ω) (f : Ω → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (h0 : μ.avg f = 0) {t : ℝ} (ht : |t| ≤ 1) :
    μ.avg (fun x ↦ Real.exp (t * f x)) ≤ Real.exp (t ^ 2) := by
  calc
    _ ≤ μ.avg (fun x ↦ f x * t + (1 + t ^ 2)) := μ.avg_mono fun x ↦ by
      simpa only [mul_comm t (f x)] using exp_linear_bound (hf x) ht
    _ = t ^ 2 + 1 := by rw [Law.avg_add, Law.avg_mul_const, Law.avg_const, h0]; ring
    _ ≤ _ := Real.add_one_le_exp _

/-- One-sided exponential concentration from a moment bound. -/
lemma upper_tail (μ : Law Ω) (X : Ω → ℝ) (m : ℕ) (ε : ℝ)
    (he : 0 < ε) (hb : ∀ x, X x ≤ m)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      μ.avg (fun x ↦ Real.exp (t * X x)) ≤ Real.exp (m * t ^ 2)) :
    μ.prob (fun x ↦ ε < X x) ≤ Real.exp (-ε ^ 2 / (8 * (m + 1))) := by
  by_cases ht : ε ≤ m
  · let t := ε / (2 * (m + 1))
    have hm0 : (0:ℝ) ≤ m := by positivity
    have ht0 : 0 < t := by unfold t; positivity
    have ht1 : t ≤ 1 := by
      unfold t
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      _ ≤ μ.avg (fun x ↦ Real.exp (t * X x) * Real.exp (-(t * ε))) := by
        apply μ.avg_mono
        intro x
        by_cases hx : ε < X x
        · rw [bit_of_true hx, ← Real.exp_add, Real.one_le_exp_iff]
          simpa only [sub_eq_add_neg, sub_nonneg] using
            sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx.le ht0.le)
        · rw [bit_of_false hx]
          positivity
      _ = μ.avg (fun x ↦ Real.exp (t * X x)) * Real.exp (-(t * ε)) :=
        μ.avg_mul_const _ _
      _ ≤ Real.exp (m * t ^ 2) * Real.exp (-(t * ε)) :=
        mul_le_mul_of_nonneg_right (hm t ht0.le ht1) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h : ((m : ℝ) + 1) * t ^ 2 + -(t * ε) = -ε ^ 2 / (4 * (m + 1)) := by
          unfold t
          field_simp
          ring
        calc
          _ ≤ ((m : ℝ) + 1) * t ^ 2 + -(t * ε) := by linarith only [sq_nonneg t]
          _ = _ := h
          _ ≤ _ := by field_simp; nlinarith only [sq_nonneg ε]
  · have hx : ∀ x, ¬ ε < X x := fun x ↦ not_lt.mpr ((hb x).trans (le_of_not_ge ht))
    simp only [Law.prob, bit_of_false (hx _), Law.avg_const]
    exact (Real.exp_pos _).le

/-- Two-sided exponential concentration from moment bounds. -/
lemma two_tail (μ : Law Ω) (X : Ω → ℝ) (m : ℕ) (ε : ℝ)
    (he : 0 < ε) (hb : ∀ x, |X x| ≤ m)
    (hm : ∀ t : ℝ, |t| ≤ 1 →
      μ.avg (fun x ↦ Real.exp (t * X x)) ≤ Real.exp (m * t ^ 2)) :
    μ.prob (fun x ↦ ε < |X x|) ≤ 2 * Real.exp (-ε ^ 2 / (8 * (m + 1))) := by
  have hu := upper_tail μ X m ε he (fun x ↦ (abs_le.mp (hb x)).2)
    (fun t h₁ h₂ ↦ hm t (by rwa [abs_of_nonneg h₁]))
  have hl := upper_tail μ (fun x ↦ -X x) m ε he
    (fun x ↦ neg_le.mp (abs_le.mp (hb x)).1) (by
      intro t h₁ h₂
      simpa only [neg_mul, mul_neg, neg_sq] using
        hm (-t) (by rwa [abs_neg, abs_of_nonneg h₁]))
  rw [two_mul]
  refine le_trans ?_ (add_le_add hu hl)
  refine le_trans ?_ (μ.prob_or_le _ _)
  exact μ.prob_mono fun x hx ↦ lt_abs.mp hx

variable {α : Type*} [Fintype α] {β : α → Type*} [∀ i, Fintype (β i)]

lemma avg_indep_prod (μ : (i : α) → Law (β i)) (T : Finset α) (f : (i : α) → β i → ℝ) :
    (Law.indep μ).avg (fun g ↦ ∏ i ∈ T, f i (g i)) = ∏ i ∈ T, (μ i).avg (f i) := by
  have h := Law.avg_indep μ (fun i x ↦ if i ∈ T then f i x else 1)
  have he (i : α) : (μ i).avg (fun x ↦ if i ∈ T then f i x else 1) =
      if i ∈ T then (μ i).avg (f i) else 1 := by
    by_cases hi : i ∈ T <;> simp [hi]
  simpa only [he, Finset.prod_ite_mem, univ_inter] using h

lemma indep_exp_bound (μ : (i : α) → Law (β i)) (T : Finset α) (f : (i : α) → β i → ℝ)
    (hf : ∀ i ∈ T, ∀ x, |f i x| ≤ 1) (h0 : ∀ i ∈ T, (μ i).avg (f i) = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    (Law.indep μ).avg (fun g ↦ Real.exp (t * ∑ i ∈ T, f i (g i))) ≤
      Real.exp (T.card * t ^ 2) := by
  simp only [mul_sum, Real.exp_sum]
  rw [avg_indep_prod μ T (fun i x ↦ Real.exp (t * f i x))]
  calc
    _ ≤ ∏ _i ∈ T, Real.exp (t ^ 2) := Finset.prod_le_prod
      (fun i _ ↦ (μ i).const_le_avg (fun x ↦ (Real.exp_pos _).le))
      (fun i hi ↦ centered_exp_bound (μ i) (f i) (hf i hi) (h0 i hi) ht)
    _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]

set_option maxHeartbeats 240000 in
lemma indep_tail (μ : (i : α) → Law (β i)) (T : Finset α) (f : (i : α) → β i → ℝ)
    (ε : ℝ) (hf : ∀ i ∈ T, ∀ x, 0 ≤ f i x ∧ f i x ≤ 1) (he : 0 < ε) :
    (Law.indep μ).prob (fun g ↦ ε < |∑ i ∈ T, (f i (g i) - (μ i).avg (f i))|) ≤
      2 * Real.exp (-ε ^ 2 / (8 * (T.card + 1))) := by
  let y : (i : α) → β i → ℝ := fun i x ↦ f i x - (μ i).avg (f i)
  have hy (i) (hi : i ∈ T) (x : β i) : |y i x| ≤ 1 := by
    have hu := (μ i).avg_le_const (fun w ↦ (hf i hi w).2)
    have hl := (μ i).const_le_avg (fun w ↦ (hf i hi w).1)
    obtain ⟨h,h'⟩ := hf i hi x
    unfold y
    exact abs_le.mpr ⟨by linarith only [h,hu], by linarith only [hl,h']⟩
  have h0 (i) (_hi : i ∈ T) : (μ i).avg (y i) = 0 := by
    unfold y
    rw [Law.avg_sub, Law.avg_const, sub_self]
  refine two_tail (Law.indep μ) (fun g : ∀ i, β i ↦ ∑ i ∈ T, y i (g i)) T.card ε he ?_
    (fun _ ht ↦ indep_exp_bound μ T y hy h0 ht)
  intro g
  refine (Finset.abs_sum_le_sum_abs (fun i ↦ y i (g i)) T).trans ?_
  simpa using sum_le_sum (s := T) (f := fun i ↦ |y i (g i)|)
    (g := fun _ ↦ (1:ℝ)) (fun i hi ↦ hy i hi (g i))

lemma exists_of_prob_lt_one (μ : Law Ω) (P : Ω → Prop) (h : μ.prob P < 1) :
    ∃ x, 0 < μ.mass x ∧ ¬ P x := by
  by_contra! hb
  apply not_le.mpr h
  rw [← μ.total]
  apply Finset.sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with he|hp
  · rw [← he, zero_mul]
  · change _ ≤ μ.mass x * bit (P x)
    rw [bit_of_true (hb x hp), mul_one]

lemma indep_mass_pos (μ : (i : α) → Law (β i)) (g : ∀ i, β i)
    (h : 0 < (Law.indep μ).mass g) (i : α) : 0 < (μ i).mass (g i) := by
  refine lt_of_le_of_ne ((μ i).nonneg _) ?_
  exact fun he ↦ h.ne (Finset.prod_eq_zero (mem_univ i) he.symm).symm

variable {E : Type*} [Fintype E]

theorem sample (μ : α → Law Ω) (T : E → Set α) (f : E → α → Ω → ℝ) (ε : E → ℝ)
    (hf : ∀ e, ∀ i ∈ T e, ∀ x, 0 ≤ f e i x ∧ f e i x ≤ 1) (he : ∀ e, 0 < ε e)
    (hc : (∑ e, 2 * Real.exp (-(ε e)^2 / (8 * ((T e).ncard + 1)))) < 1) :
    ∃ g : α → Ω, (∀ i, 0 < (μ i).mass (g i)) ∧
      ∀ e, |∑ i ∈ (T e).toFinset, (f e i (g i) - (μ i).avg (f e i))| ≤ ε e := by
  let P := fun e (g : α → Ω) ↦ ε e < |∑ i ∈ (T e).toFinset, (f e i (g i) - (μ i).avg (f e i))|
  have hb : (Law.indep μ).prob (fun g ↦ ∃ e, P e g) < 1 := by
    refine lt_of_le_of_lt ((Law.indep μ).prob_exists_le P) ?_
    refine lt_of_le_of_lt (sum_le_sum ?_) hc
    intro e _
    have ht : (T e).ncard = (T e).toFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
    rw [ht]
    exact indep_tail μ (T e).toFinset (f e) (ε e)
      (fun i hi ↦ hf e i (Set.mem_toFinset.mp hi)) (he e)
  obtain ⟨g,hg,h⟩ := exists_of_prob_lt_one _ _ hb
  exact ⟨g, indep_mass_pos μ g hg, fun e ↦ le_of_not_gt (fun h' ↦ h ⟨e,h'⟩)⟩


lemma tail_poly {k n m : ℕ} (hk : 100 ≤ k) (hn : k^100 ≤ n) (hm : m ≤ n) :
    2 * Real.exp (-((n : ℝ)/k^10)^2 / (8 * (m+1))) ≤ 1/(n : ℝ)^11 := by
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hk1 : (1:ℝ) ≤ k := by linarith
  have hn' : (k:ℝ)^100 ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := (one_le_pow₀ hk1).trans hn'
  have hn0 : (0:ℝ) < n := by linarith
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  let x := ((n : ℝ)/k^10)^2 / (8 * (m+1))
  let y := (n : ℝ) / (384 * k^20)
  have hy0 : 0 < y := by unfold y; positivity
  have hxy : 24*y ≤ x := by
    unfold x y
    field_simp
    linarith only [hm', hn1]
  have hky : 3 * 384^2 * (k:ℝ)^40 ≤ n := by
    calc
      _ ≤ (k:ℝ)^3 * k^40 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (3:ℝ) * 384^2 ≤ 100^3)
          (pow_le_pow_left₀ (by norm_num) hk' 3)
      _ = (k:ℝ)^43 := by ring
      _ ≤ (k:ℝ)^100 := pow_le_pow_right₀ hk1 (by norm_num)
      _ ≤ _ := hn'
  have hy : 3*(n:ℝ) ≤ y^2 := by
    unfold y
    field_simp
    linarith only [hky]
  have hex : 2*(n:ℝ)^11 ≤ Real.exp x := by
    calc
      _ ≤ 3^12 * (n:ℝ)^12 :=
        mul_le_mul (by norm_num) (pow_le_pow_right₀ hn1 (by norm_num)) (by positivity) (by norm_num)
      _ = (3*(n:ℝ))^12 := (mul_pow _ _ _).symm
      _ ≤ (y^2)^12 := pow_le_pow_left₀ (by positivity) hy 12
      _ = y^24 := by ring
      _ ≤ (Real.exp y)^24 := pow_le_pow_left₀ hy0.le
        (le_trans (by linarith : y ≤ y+1) (Real.add_one_le_exp y)) 24
      _ = Real.exp (24*y) := by simpa using (Real.exp_nat_mul y 24).symm
      _ ≤ _ := Real.exp_le_exp.mpr hxy
  rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul]
  exact hex

lemma poly_sum {k n : ℕ} (m : E → ℕ) (hk : 100 ≤ k) (hn : k^100 ≤ n)
    (hE : Fintype.card E ≤ n^10) (hT : ∀ e, m e ≤ n) :
    (∑ e, 2 * Real.exp (-((n:ℝ)/k^10)^2 / (8 * (m e + 1)))) ≤ 1/(n:ℝ) := by
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  calc
    _ ≤ ∑ _e : E, 1/(n:ℝ)^11 := sum_le_sum fun e _ ↦ tail_poly hk hn (hT e)
    _ = (Fintype.card E:ℝ) * (1/(n:ℝ)^11) := by simp
    _ ≤ (n:ℝ)^10 * (1/(n:ℝ)^11) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hE) (by positivity)
    _ = _ := by field_simp

lemma one_div_lt_of_large {k n : ℕ} (hk : 100 ≤ k) (hn : k^100 ≤ n) :
    1 / (n:ℝ) < 1 := by
  have hn1 : 1 < n := calc
    1 < k := by omega
    _ ≤ k^100 := by
      simpa using pow_le_pow_right₀ (a := k) (by omega : 1 ≤ k) (by norm_num : (1:ℕ) ≤ 100)
    _ ≤ n := hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < n), one_mul]
  exact hn'

/-- Simultaneous unit-interval tests, with a polynomial number of events. -/
theorem sample_poly (μ : α → Law Ω) (T : E → Set α) (f : E → α → Ω → ℝ) (k n : ℕ)
    (hf : ∀ e, ∀ i ∈ T e, ∀ x, 0 ≤ f e i x ∧ f e i x ≤ 1)
    (hk : 100 ≤ k) (hn : k^100 ≤ n) (hE : Fintype.card E ≤ n^10)
    (hT : ∀ e, (T e).ncard ≤ n) :
    ∃ g : α → Ω, (∀ i, 0 < (μ i).mass (g i)) ∧
      ∀ e, |∑ i ∈ (T e).toFinset, (f e i (g i) - (μ i).avg (f e i))| ≤ (n:ℝ)/k^10 := by
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  exact sample μ T f (fun _ ↦ (n:ℝ)/k^10) hf (fun _ ↦ by positivity)
    (lt_of_le_of_lt (poly_sum (fun e ↦ (T e).ncard) hk hn hE hT) (one_div_lt_of_large hk hn))

end Rota.Full
