import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
## The finite Gram inequality for the two tangent families

Take the real part of the weighted Gram entry to obtain z.
The two nonnegative arrays P and Q are the absolute values of
the projection entries. This file starts at the three cancellations,
the common diagonal, the two Frobenius identities and the coherence
bound. The construction and balancing of the projections are separate.
-/

namespace PencilGram23
open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem charge (a b : Prop) [Decidable a] [Decidable b]
    (μ z x : ℝ) (hμ : 0 ≤ μ)
    (hz : |z| ≤ (if a then 1 else μ) * (if b then 1 else μ) * x) :
    z - (1+μ) * (if a then z else 0) - (1+μ) * (if b then z else 0) +
    (1+μ)^2 * (if a ∧ b then z else 0) ≤ μ^2 * x := by
  by_cases ha : a
  · by_cases hb : b
    · simp only [ha, hb, and_self, ↓reduceIte, one_mul] at hz ⊢
      convert mul_le_mul_of_nonneg_left ((le_abs_self z).trans hz) (sq_nonneg μ) using 1
      ring
    · simp only [ha, hb, and_false, ↓reduceIte, one_mul] at hz ⊢
      convert mul_le_mul_of_nonneg_left ((neg_le_abs z).trans hz) hμ using 1 <;> ring
  · by_cases hb : b
    · simp only [ha, hb, false_and, ↓reduceIte, mul_one] at hz ⊢
      convert mul_le_mul_of_nonneg_left ((neg_le_abs z).trans hz) hμ using 1 <;> ring
    · simpa [ha, hb, pow_two] using (le_abs_self z).trans hz

/-- With N rows and N columns the conclusion is m(1+μ)² ≤ N² μ². -/
theorem coherence_bound
    (p : I × J → ℝ) (P Q z : (I × J) × (I × J) → ℝ)
    (μ m : ℝ) (hμ : 0 ≤ μ) (hm : 0 < m)
    (trace : ∑ e, p e = m)
    (frobP : ∑ e, P e ^ 2 = m) (frobQ : ∑ e, Q e ^ 2 = m)
    (diag : ∀ e, z (e,e) = p e ^ 2)
    (hzero : ∑ e, z e = 0)
    (hrow : (∑ e, if e.1.1 = e.2.1 then z e else 0) = 0)
    (hcol : (∑ e, if e.1.2 = e.2.2 then z e else 0) = 0)
    (hbound : ∀ e, |z e| ≤ (if e.1.1 = e.2.1 then 1 else μ) *
        (if e.1.2 = e.2.2 then 1 else μ) * (P e * Q e)) :
    m * (1+μ)^2 ≤ (Fintype.card (I × J) : ℝ) * μ^2 := by
  have same : (∑ e, if e.1.1 = e.2.1 ∧ e.1.2 = e.2.2 then z e else 0) =
      ∑ e, p e ^ 2 := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [← Prod.ext_iff]
    rw [Fintype.sum_ite_eq,diag]
  have mass : ∑ e, P e * Q e ≤ m := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ P Q
    rw [frobP, frobQ] at h
    nlinarith
  have charged := sum_le_sum (s := univ) fun e _ =>
    charge (e.1.1 = e.2.1) (e.1.2 = e.2.2) μ (z e) (P e * Q e) hμ (hbound e)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hzero,hrow,hcol,same,mul_zero,sub_zero,zero_add] at charged
  have key := charged.trans (mul_le_mul_of_nonneg_left mass (sq_nonneg μ))
  have lower := sq_sum_le_card_mul_sum_sq (s := univ) (f := p)
  rw [trace,card_univ] at lower
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = (1+μ)^2 * m^2 := by ring
    _ ≤ (1+μ)^2 * (↑(Fintype.card (I × J)) * ∑ e, p e ^ 2) :=
          mul_le_mul_of_nonneg_left lower (sq_nonneg _)
    _ = ↑(Fintype.card (I × J)) * ((1+μ)^2 * ∑ e, p e ^ 2) := by ring
    _ ≤ ↑(Fintype.card (I × J)) * (μ^2*m) :=
          mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end PencilGram23
