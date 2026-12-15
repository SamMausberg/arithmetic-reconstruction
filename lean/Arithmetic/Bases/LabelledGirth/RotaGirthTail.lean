import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! Elementary exponential-moment bounds for independent binary marks. -/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n a b : ℕ}

def marks (ι : Type*) [Fintype ι] [DecidableEq ι] {a : ℕ} (ha : 0 < a) : Law (ι → Bool) :=
  Law.indep fun _ ↦ Law.coin (1 / (a : ℝ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity))

def weight (w : ι → ℝ) (B : ι → Bool) : ℝ := ∑ i, if B i then w i else 0

lemma mark_avg (ha : 0 < a) (f : ι → Bool → ℝ) :
    (marks ι ha).avg (fun B ↦ ∏ i, f i (B i)) =
      ∏ i, ((1 - 1 / (a : ℝ)) * f i false + (1 / (a : ℝ)) * f i true) := by
  unfold marks
  rw [Law.avg_indep _ f]
  exact prod_congr rfl fun i _ ↦ Law.avg_coin _ _ _ _

lemma weight_tail (ha : 0 < a) (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (z t : ℝ) (ht : 0 ≤ t) :
    (marks ι ha).prob (fun B ↦ z ≤ weight w B) ≤
      Real.exp (((Real.exp t - 1) / a) * (∑ i, w i) - t * z) := by
  let f := fun i (b : Bool) ↦ Real.exp (t * (if b then w i else 0))
  have hpoint (B : ι → Bool) :
      bit (z ≤ weight w B) ≤ (∏ i, f i (B i)) * Real.exp (-(t*z)) := by
    have he : (∏ i, f i (B i)) = Real.exp (t * weight w B) := by
      unfold weight f
      rw [mul_sum, Real.exp_sum]
    rw [he, ← Real.exp_add]
    by_cases hb : z ≤ weight w B
    · rw [bit_of_true hb, ← Real.exp_zero, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hb ht]
    · rw [bit_of_false hb]
      exact (Real.exp_pos _).le
  apply ((marks ι ha).avg_mono hpoint).trans
  rw [Law.avg_mul_const, mark_avg, sub_eq_add_neg _ (t * z), Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro i _
    have hp : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)
    unfold f
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
  · intro i _
    obtain ⟨hw₀, hw₁⟩ := hw i
    have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr hw₁) hw₀ (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcv
    apply le_trans _ (Real.add_one_le_exp _)
    simp only [f, Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero]
    rw [mul_comm t]
    have hu := mul_le_mul_of_nonneg_left hcv (show 0 ≤ 1 / (a : ℝ) by positivity)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith

lemma mark_tail_two (ha : 0 < a) (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hs : (∑ i, w i) = (n : ℝ)) :
    (marks ι ha).prob (fun B ↦ 2 * (n : ℝ) / a ≤ weight w B) ≤
      Real.exp (-(n : ℝ) / (4 * a)) := by
  apply (weight_tail ha w hw _ 1 (by norm_num)).trans
  rw [hs, Real.exp_le_exp]
  have hh : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have hapos : (0:ℝ) < a := by positivity
  field_simp
  nlinarith [show (0 : ℝ) ≤ n by positivity]

lemma mark_tail_large (hb : 0 < b) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) (hs : (∑ i, w i) ≤ 2 * (s : ℝ) / n)
    (t : ℝ) (ht : 0 ≤ t) :
    (marks ι hb).prob (fun B ↦ (s : ℝ) / (a * n : ℝ) ≤ weight w B) ≤
      Real.exp ((2 * Real.exp t / (b : ℝ) - t / a) * s / n) := by
  apply (weight_tail hb w hw _ t ht).trans
  rw [Real.exp_le_exp]
  have hx : ((Real.exp t - 1) / b) * (∑ i, w i) ≤
      Real.exp t / b * (2 * (s : ℝ) / n) := by
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) hs
      (sum_nonneg fun i _ ↦ (hw i).1) (by positivity)
  apply (sub_le_sub_right hx _).trans
  exact le_of_eq (by ring)

end Rota.Girth
