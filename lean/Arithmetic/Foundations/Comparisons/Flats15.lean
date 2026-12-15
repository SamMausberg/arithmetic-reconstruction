import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The affine part of the local test for a common basis.
We keep the barycentre *and* optimize a prescribed linear score. Thus a
test on small supports controls all representing probabilities, including
those for points with nonunique barycentric coordinates. The pivot is the
one in Mathlib's Caratheodory.mem_convexHull_erase with a choice of sign.
-/

open Finset Module
namespace Flats15

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem oriented {s : Finset E} (c : E → ℝ)
    (h : ¬AffineIndependent ℝ ((↑) : s → E)) :
    ∃ g : E → ℝ, (∑ i ∈ s, g i • i) = 0 ∧ (∑ i ∈ s, g i) = 0 ∧
      (∑ i ∈ s, g i * c i) ≤ 0 ∧ ∃ i ∈ s, 0 < g i := by
  obtain ⟨f, fv, fm, fx⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind h
  rcases le_total (∑ i ∈ s, f i * c i) 0 with h₁ | h₁
  · exact ⟨f, fv, fm, h₁, exists_pos_of_sum_zero_of_exists_nonzero f fm fx⟩
  have hn : (∑ i ∈ s, -f i) = 0 := by simp [fm]
  refine ⟨fun i => -f i, ?_, hn, ?_, exists_pos_of_sum_zero_of_exists_nonzero _ hn ?_⟩
  · simp [neg_smul, fv]
  · simpa only [neg_mul, sum_neg_distrib, neg_nonpos] using h₁
  · simpa only [neg_ne_zero] using fx

/-- A sharp support bound for a linear objective at a fixed barycentre. -/
theorem small_support [FiniteDimensional ℝ E] (s : Finset E) (c : E → ℝ) (v : E) (b : ℝ)
    (test : ∀ t ⊆ s, t.card ≤ finrank ℝ E + 1 →
      ∀ q : E → ℝ, (∀ i ∈ t, 0 ≤ q i) → (∑ i ∈ t, q i) = 1 →
        (∑ i ∈ t, q i • i) = v → (∑ i ∈ t, q i * c i) ≤ b)
    (f : E → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (mass : (∑ i ∈ s, f i) = 1) (mean : (∑ i ∈ s, f i • i) = v) :
    (∑ i ∈ s, f i * c i) ≤ b := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases dep : AffineIndependent ℝ ((↑) : s → E)
    · have ne : s.Nonempty := by
        by_contra he
        simp [Finset.not_nonempty_iff_eq_empty.mp he] at mass
      haveI : Nonempty ↥s := ne.to_subtype
      have le : s.card ≤ finrank ℝ E + 1 := by
        rw [← Fintype.card_coe, ← dep.finrank_vectorSpan_add_one]
        exact Nat.add_le_add_right (Submodule.finrank_le _) _
      exact test s (Subset.refl _) le f hf mass mean
    obtain ⟨g, gv, gm, gc, j, js, hj⟩ := oriented c dep
    let pos := s.filter fun i => 0 < g i
    obtain ⟨i, hi, least⟩ := pos.exists_min_image (fun i => f i / g i)
      ⟨j, mem_filter.mpr ⟨js, hj⟩⟩
    obtain ⟨is, ig⟩ := mem_filter.mp hi
    let a := f i / g i
    have an : 0 ≤ a := div_nonneg (hf i is) ig.le
    let q := fun x => f x - a * g x
    have qi : q i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (f i) ig.ne').symm
    have nn : ∀ x ∈ s.erase i, 0 ≤ q x := by
      intro x hx
      have xs := (mem_erase.mp hx).2
      apply sub_nonneg.mpr
      rcases lt_or_ge 0 (g x) with e | e
      · exact (le_div_iff₀ e).mp (least x (mem_filter.mpr ⟨xs, e⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos an e).trans (hf x xs)
    have qm : (∑ x ∈ s.erase i, q x) = 1 := by
      rw [sum_erase s qi]
      simp only [q, sum_sub_distrib, ← mul_sum, mass, gm, mul_zero, sub_zero]
    have qv : (∑ x ∈ s.erase i, q x • x) = v := by
      rw [sum_erase s (f := fun x => q x • x) (by simp only [qi, zero_smul])]
      simp only [q, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, mean, gv, smul_zero,
        sub_zero]
    have upper := ih _ (erase_ssubset is)
      (fun t ht => test t (ht.trans (erase_subset i s))) q nn qm qv
    rw [sum_erase s (f := fun x => q x * c x) (by simp only [qi, zero_mul])] at upper
    simp only [q, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at upper
    linarith [mul_nonpos_of_nonneg_of_nonpos an gc]

end Flats15
