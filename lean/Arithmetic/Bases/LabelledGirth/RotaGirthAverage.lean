import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite weighted averages. No measure-theoretic assumptions are needed. -/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

/-- The real zero-one value of a proposition. -/
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_of_true {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]
@[simp] lemma bit_of_false {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit, h]
lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
lemma bit_le_one (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp
lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · simp [hp, h hp]
  · rw [bit_of_false hp]
    exact bit_nonneg _

lemma bit_forall {ι : Type*} [Fintype ι] (P : ι → Prop) :
    bit (∀ i, P i) = ∏ i, bit (P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [bit_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (bit_of_false hi)).symm

lemma bit_exists_le {ι : Type*} [Fintype ι] (P : ι → Prop) :
    bit (∃ i, P i) ≤ ∑ i, bit (P i) := by
  by_cases h : ∃ i, P i
  · rw [bit_of_true h]
    obtain ⟨i, hi⟩ := h
    exact (bit_of_true hi).symm.le.trans
      (single_le_sum (f := fun i ↦ bit (P i)) (fun _ _ ↦ bit_nonneg _) (mem_univ i))
  · rw [bit_of_false h]
    exact sum_nonneg (fun _ _ ↦ bit_nonneg _)

lemma bit_or_le (P Q : Prop) : bit (P ∨ Q) ≤ bit P + bit Q := by
  by_cases hp : P
  · simpa [hp] using bit_nonneg Q
  · simp [hp]

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ w, 0 ≤ mass w
  total : ∑ w, mass w = 1

namespace Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ w, μ.mass w * f w
def prob (P : Ω → Prop) : ℝ := μ.avg (fun w ↦ bit (P w))

lemma avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (μ.nonneg w)

lemma avg_congr {f g : Ω → ℝ} (h : ∀ w, f w = g w) : μ.avg f = μ.avg g := by
  rw [funext h]

@[simp] lemma avg_const (r : ℝ) : μ.avg (fun _ ↦ r) = r := by
  rw [avg, ← sum_mul, μ.total, one_mul]

lemma avg_add (f g : Ω → ℝ) : μ.avg (fun w ↦ f w + g w) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (f g : Ω → ℝ) : μ.avg (fun w ↦ f w - g w) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul_const (f : Ω → ℝ) (r : ℝ) :
    μ.avg (fun w ↦ f w * r) = μ.avg f * r := by
  simp only [avg, sum_mul, mul_assoc]

lemma avg_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ) :
    μ.avg (fun w ↦ ∑ i ∈ S, f i w) = ∑ i ∈ S, μ.avg (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

lemma avg_le_const {f : Ω → ℝ} {r : ℝ} (h : ∀ w, f w ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono (g := fun _ ↦ r) h).trans_eq (μ.avg_const _)

lemma const_le_avg {f : Ω → ℝ} {r : ℝ} (h : ∀ w, r ≤ f w) : r ≤ μ.avg f :=
  (μ.avg_const _).symm.le.trans (μ.avg_mono h)

lemma prob_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : μ.prob P ≤ μ.prob Q :=
  μ.avg_mono fun w ↦ bit_mono (h w)

lemma prob_or_le (P Q : Ω → Prop) :
    μ.prob (fun w ↦ P w ∨ Q w) ≤ μ.prob P + μ.prob Q := by
  unfold prob
  rw [← avg_add]
  exact μ.avg_mono fun _ ↦ bit_or_le _ _

lemma prob_exists_le {ι : Type*} [Fintype ι] (P : ι → Ω → Prop) :
    μ.prob (fun w ↦ ∃ i, P i w) ≤ ∑ i, μ.prob (P i) := by
  unfold prob
  rw [← avg_sum]
  exact μ.avg_mono fun _ ↦ bit_exists_le _

lemma prob_exists_le_mul {ι : Type*} [Fintype ι] {r : ℝ} (P : ι → Ω → Prop)
    (h : ∀ i, μ.prob (P i) ≤ r) :
    μ.prob (fun w ↦ ∃ i, P i w) ≤ Fintype.card ι * r := by
  refine (μ.prob_exists_le P).trans ?_
  simpa using sum_le_sum (s := univ) (f := fun i ↦ μ.prob (P i))
    (g := fun _ ↦ r) (fun i _ ↦ h i)

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]

def coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp, hp']
  total := by simp

lemma avg_coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) :
    (coin p hp hp').avg f = (1-p) * f false + p * f true := by
  simp [avg, coin, add_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]

def indep (ν : ∀ i, Law (β i)) : Law (∀ i, β i) where
  mass w := ∏ i, (ν i).mass (w i)
  nonneg w := prod_nonneg fun i _ ↦ (ν i).nonneg _
  total := by rw [← Fintype.prod_sum (fun i b ↦ (ν i).mass b)]; simp [Law.total]

lemma avg_indep (ν : ∀ i, Law (β i)) (f : ∀ i, β i → ℝ) :
    (indep ν).avg (fun w ↦ ∏ i, f i (w i)) = ∏ i, (ν i).avg (f i) := by
  simp only [avg, indep, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b ↦ (ν i).mass b * f i b)).symm

lemma prob_indep (ν : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) :
    (indep ν).prob (fun w ↦ ∀ i, P i (w i)) = ∏ i, (ν i).prob (P i) := by
  simp only [prob, bit_forall]
  exact avg_indep ν (fun i w ↦ bit (P i w))

end Law
end Rota.Girth
