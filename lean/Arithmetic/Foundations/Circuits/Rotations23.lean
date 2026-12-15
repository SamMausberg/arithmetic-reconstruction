import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp

/-!
# Restricting the character bound to an orthogonal subgroup

Here n is the number of gaps between consecutive absolute highest weights.
The entries g j below equal one plus those gaps. Murnaghan's branching rule
gives the product of the g j as the number of constituents. The difference
factors in Weyl's dimension formula are the interval averages of g.

The proofs below give the full harmonic bound and the concave transfer
of character ratios. The representation theory, mixing estimate and
identification of the random walk are in paper KW.
-/

namespace Rotations23

open Finset Real

noncomputable section

def intervalMean (g : ℕ → ℝ) (i h : ℕ) : ℝ :=
  (∑ j ∈ Ico i (i+h), g j) / h

def branchCount (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, g j

def differenceFactors (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ h ∈ Icc 1 n, ∏ i ∈ range (n+1-h), intervalMean g i h

def harmonicSum (n : ℕ) : ℝ := ∑ h ∈ Icc 1 n, (1 : ℝ) / h

/-- Every j lies in at least one interval of any prescribed length.
Assign it to the interval starting at min j (n-h). -/
theorem cover_by_intervals (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) {n h : ℕ}
    (hh : 0 < h) (hn : h ≤ n) :
    ∑ j ∈ range n, f j ≤
      ∑ i ∈ range (n+1-h), ∑ j ∈ Ico i (i+h), f j := by
  let start (j : ℕ) := min j (n-h)
  have hstart (j : ℕ) : start j ∈ range (n+1-h) := by
    simp only [mem_range, start]
    omega
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ range (n+1-h), if start j = i then f j else 0 := by
      apply sum_congr rfl
      intro j _
      rw [sum_ite_eq _ (start j) (fun _ => f j), if_pos (hstart j)]
    _ = ∑ i ∈ range (n+1-h), ∑ j ∈ range n with start j = i, f j := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [mem_filter, mem_range, start] at hj
        rw [mem_Ico]
        omega
      · exact fun j _ _ => hf j

theorem log_intervalMean (g : ℕ → ℝ) (hg : ∀ j, 1 ≤ g j)
    (i h : ℕ) (hh : 0 < h) :
    (∑ j ∈ Ico i (i+h), log (g j)) / (h : ℝ) ≤ log (intervalMean g i h) := by
  have h' : (h : ℝ) ≠ 0 := by positivity
  have hw : ∑ _ ∈ Ico i (i+h), (h : ℝ)⁻¹ = 1 := by
    simp [h']
  have hpos (j : ℕ) (_ : j ∈ Ico i (i+h)) : g j ∈ Set.Ioi (0:ℝ) :=
    lt_of_lt_of_le zero_lt_one (hg j)
  have avg := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ => by positivity) hw hpos
  simp only [smul_eq_mul, ← Finset.mul_sum] at avg
  simpa only [intervalMean, div_eq_inv_mul] using avg

theorem mean_pos (g : ℕ → ℝ) (hg : ∀ j, 1 ≤ g j) (i h : ℕ) (hh : 0 < h) :
    0 < intervalMean g i h := by
  apply div_pos _ (by positivity)
  apply sum_pos
  · exact fun j _ => lt_of_lt_of_le zero_lt_one (hg j)
  · exact ⟨i, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

theorem harmonic_branch_bound (g : ℕ → ℝ) (hg : ∀ j, 1 ≤ g j) (n : ℕ) :
    harmonicSum n * log (branchCount g n) ≤ log (differenceFactors g n) := by
  unfold harmonicSum branchCount differenceFactors
  have pg : ∀ j, 0 < g j := fun j => lt_of_lt_of_le zero_lt_one (hg j)
  rw [Real.log_prod _ g (fun j _ => (pg j).ne'), Finset.sum_mul]
  rw [Real.log_prod _ _ (by
    intro h hh
    exact prod_ne_zero_iff.mpr (fun i _ => (mean_pos g hg i h (mem_Icc.mp hh).1).ne'))]
  apply sum_le_sum
  intro h hh
  obtain ⟨hh, hn⟩ := mem_Icc.mp hh
  rw [Real.log_prod _ _ (fun i _ => (mean_pos g hg i h hh).ne')]
  rw [one_div, ← div_eq_inv_mul]
  have cover := cover_by_intervals (fun j => log (g j)) (fun j => log_nonneg (hg j)) hh hn
  apply (div_le_div_of_nonneg_right cover (Nat.cast_nonneg h)).trans
  rw [Finset.sum_div]
  exact sum_le_sum (fun i _ => log_intervalMean g hg i h hh)

/-- Average the ratios with weights proportional to the dimensions.
The inequality includes trivial one-dimensional constituents. -/
theorem transfer_ratios {ι : Type} [Fintype ι] [Nonempty ι]
    (dim : ι → ℝ) (ratio : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : ∀ j, 0 < dim j) (hr : ∀ j, ‖ratio j‖ ≤ dim j ^ (-a)) :
    ‖∑ j, (dim j : ℂ) * ratio j‖ / (∑ j, dim j) ≤
      ((Fintype.card ι : ℝ) / (∑ j, dim j)) ^ a := by
  have hD : 0 < ∑ j, dim j := sum_pos (fun j _ => hd j) univ_nonempty
  have hB : (0 : ℝ) < Fintype.card ι := by positivity
  have hw : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [hB.ne']
  have avg := (Real.concaveOn_rpow (show 0 ≤ 1-a by linarith)
      (show 1-a ≤ 1 by linarith)).le_map_sum
    (fun _ _ => by positivity) hw (fun j _ => show dim j ∈ Set.Ici (0 : ℝ) from (hd j).le)
  simp only [smul_eq_mul, ← Finset.mul_sum] at avg
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at avg
  have triangle : ‖∑ j, (dim j : ℂ) * ratio j‖ ≤ ∑ j, (dim j) ^ (1-a) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd j),
      sub_eq_add_neg, Real.rpow_add (hd j), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hr j) (hd j).le
  apply (div_le_div_of_nonneg_right triangle hD.le).trans
  apply (div_le_div_of_nonneg_right ((div_le_iff₀ hB).mp avg) hD.le).trans
  rw [Real.rpow_sub (div_pos hD hB), Real.rpow_one,
    Real.div_rpow hD.le hB.le, Real.div_rpow hB.le hD.le]
  apply le_of_eq
  field_simp

end

end Rotations23
