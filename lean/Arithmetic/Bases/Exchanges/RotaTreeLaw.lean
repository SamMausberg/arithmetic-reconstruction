import Arithmetic.Bases.Exchanges.RotaTree
import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Tactic.FieldSimp

/-!
# Finite sampling operations for request trees

Sequential draws, independent pairs, and rejection on an event of probability
at least one half. These lemmas use only sums over finite types.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Tree
open Finset

variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]

def pointLaw (x : Ω) : Law Ω where
  mass y := if y = x then 1 else 0
  nonneg y := by split <;> simp
  total := by simp

@[simp] lemma point_avg (x : Ω) (f : Ω → ℝ) : (pointLaw x).avg f = f x := by
  simp [Law.avg, pointLaw]

@[simp] lemma point_prob (x : Ω) (P : Ω → Prop) : (pointLaw x).prob P = bit (P x) :=
  point_avg x (fun y ↦ bit (P y))

def bindLaw (μ : Law Ω) (ν : Ω → Law Ψ) : Law Ψ where
  mass y := μ.avg (fun x ↦ (ν x).mass y)
  nonneg y := μ.const_le_avg (fun x ↦ (ν x).nonneg y)
  total := by
    rw [← μ.avg_sum univ (fun y x ↦ (ν x).mass y)]
    simp [Law.total]

lemma bind_avg (μ : Law Ω) (ν : Ω → Law Ψ) (f : Ψ → ℝ) :
    (bindLaw μ ν).avg f = μ.avg (fun x ↦ (ν x).avg f) := by
  simp only [Law.avg, bindLaw, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma bind_prob (μ : Law Ω) (ν : Ω → Law Ψ) (P : Ψ → Prop) :
    (bindLaw μ ν).prob P = μ.avg (fun x ↦ (ν x).prob P) :=
  bind_avg μ ν (fun y ↦ bit (P y))

def independent (μ : Law Ω) (ν : Law Ψ) : Law (Ω × Ψ) :=
  bindLaw μ (fun x ↦ bindLaw ν (fun y ↦ pointLaw (x,y)))

lemma independent_avg (μ : Law Ω) (ν : Law Ψ) (f : Ω × Ψ → ℝ) :
    (independent μ ν).avg f = μ.avg (fun x ↦ ν.avg (fun y ↦ f (x,y))) := by
  simp only [independent, bind_avg, point_avg]

lemma independent_prob (μ : Law Ω) (ν : Law Ψ) (P : Ω × Ψ → Prop) :
    (independent μ ν).prob P = μ.avg (fun x ↦ ν.prob (fun y ↦ P (x,y))) :=
  independent_avg μ ν (fun z ↦ bit (P z))

lemma independent_left (μ : Law Ω) (ν : Law Ψ) (P : Ω → Prop) :
    (independent μ ν).prob (fun z ↦ P z.1) = μ.prob P := by
  simp only [Law.prob, independent_avg, Law.avg_const]

lemma independent_right (μ : Law Ω) (ν : Law Ψ) (P : Ψ → Prop) :
    (independent μ ν).prob (fun z ↦ P z.2) = ν.prob P := by
  simp only [Law.prob, independent_avg, Law.avg_const]

lemma independent_and (μ : Law Ω) (ν : Law Ψ) (P : Ω → Prop) (Q : Ψ → Prop) :
    (independent μ ν).prob (fun z ↦ P z.1 ∧ Q z.2) = μ.prob P * ν.prob Q := by
  rw [independent_prob]
  unfold Law.prob
  rw [← Law.avg_mul_const]
  apply Law.avg_congr
  intro x
  by_cases hx : P x <;> simp [hx]

lemma prob_compl (μ : Law Ω) (P : Ω → Prop) :
    μ.prob (fun x ↦ ¬ P x) = 1 - μ.prob P := by
  unfold Law.prob
  have h (x : Ω) : bit (¬ P x) = 1 - bit (P x) := by
    by_cases hx : P x <;> simp [hx]
  simp_rw [h]
  rw [Law.avg_sub, Law.avg_const]

lemma avg_nonneg (μ : Law Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.avg f :=
  μ.const_le_avg hf

lemma avg_sq_le (μ : Law Ω) (f : Ω → ℝ) :
    μ.avg f ^ 2 ≤ μ.avg (fun x ↦ f x ^ 2) := by
  have h : 0 ≤ μ.avg (fun x ↦ f x ^ 2 - f x * (2 * μ.avg f) + μ.avg f ^ 2) :=
    avg_nonneg μ fun x ↦ by nlinarith only [sq_nonneg (f x - μ.avg f)]
  rw [Law.avg_add, Law.avg_sub, Law.avg_const, Law.avg_mul_const] at h
  linarith only [h]

/-- Selection on a high-probability event, followed by a deterministic map. -/
def selectLaw (μ : Law Ω) (P : Ω → Prop) (hp : 1/2 ≤ μ.prob P) : Law Ω where
  mass x := μ.mass x * bit (P x) / μ.prob P
  nonneg x := div_nonneg (mul_nonneg (μ.nonneg _) (bit_nonneg _)) (by linarith)
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (show μ.prob P ≠ 0 by linarith)

def draw (μ : Law Ω) (P : Ω → Prop) (hp : 1/2 ≤ μ.prob P) (f : Ω → Ψ) : Law Ψ :=
  bindLaw (selectLaw μ P hp) (fun x ↦ pointLaw (f x))

lemma draw_le (μ : Law Ω) {P : Ω → Prop} (hp : 1/2 ≤ μ.prob P) (f : Ω → Ψ)
    (g : Ψ → ℝ) (h : Ω → ℝ) (hn : ∀ x, 0 ≤ h x)
    (hg : ∀ x, P x → g (f x) ≤ h x) :
    (draw μ P hp f).avg g ≤ 2 * μ.avg h := by
  have hp' : 0 < μ.prob P := by linarith
  simp only [draw, bind_avg, point_avg]
  unfold Law.avg
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  change μ.mass x * bit (P x) / μ.prob P * g (f x) ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hp']
  have hnm := mul_nonneg (μ.nonneg x) (hn x)
  by_cases hx : P x
  · rw [bit_of_true hx, mul_one]
    apply (mul_le_mul_of_nonneg_left (hg x hx) (μ.nonneg x)).trans
    linarith only [mul_le_mul_of_nonneg_left hp hnm]
  · rw [bit_of_false hx, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hnm) hp'.le

end Rota.Girth.Tree
