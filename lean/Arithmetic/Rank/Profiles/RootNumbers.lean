import Arithmetic.Rank.Profiles.RootInfimum
import Arithmetic.Rank.Profiles.FibonacciPolynomial
import Arithmetic.Rank.Machines.RankUniversalTranscendence
import Mathlib.RingTheory.Real.Irrational

/-! Explicit finite graphs with field-independent algebraic irrational and
transcendental fractional Haemers bounds. The field comes last. -/
namespace NCPoly.Graph
open RankGap.Graph922
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem golden_shift : Irrational ((Real.sqrt 5 - 1) / 2) := by
  have h : Nat.Prime 5 := by decide
  simpa using (h.irrational_sqrt.sub_natCast 1).div_natCast (show (2:ℕ) ≠ 0 by decide)

variable (K : Type*) [Field K]

open FibonacciRank.Polynomial in
theorem golden :
    fractionalHaemers K (graph objective) = (base objective:ℝ) + (Real.sqrt 5 - 1) / 2 ∧
    Irrational (fractionalHaemers K (graph objective)) ∧
    fractionalHaemers K (graph objective) ∉ ratios K (graph objective) := by
  obtain ⟨hv,hu⟩ := FibonacciRank.Polynomial.infimum K
  refine ⟨value objective K hv, ?_, unattained objective K hv hu⟩
  rw [value objective K hv]
  exact golden_shift.natCast_add _

open RankUniversal.Factorial in
theorem liouville :
    fractionalHaemers K (graph matrix) = (base matrix:ℝ) + (5/4 - liouvilleNumber 4) ∧
    Transcendental ℤ (fractionalHaemers K (graph matrix)) ∧
    fractionalHaemers K (graph matrix) ∉ ratios K (graph matrix) := by
  obtain ⟨hv,hu,ht⟩ := RankUniversal.Factorial.infimum K
  refine ⟨value matrix K hv, ?_, unattained matrix K hv hu⟩
  rw [value matrix K hv]
  intro h
  have he := h.sub (isAlgebraic_nat (base matrix))
  rw [add_sub_cancel_left] at he
  exact ht he

/-- The graph, its vertex set and the transcendental value are
all independent of the field. -/
theorem universal_transcendence :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (x : ℝ),
      Transcendental ℤ x ∧ ∀ (k : Type*) [Field k],
        fractionalHaemers k G = x ∧ x ∉ ratios k G := by
  let F := RankUniversal.Factorial.matrix
  refine ⟨Nodes F,inferInstance,graph F,_,(liouville ℚ).2.1,?_⟩
  intro k _
  have hv : fractionalHaemers k (graph F) = fractionalHaemers ℚ (graph F) :=
    (liouville k).1.trans (liouville ℚ).1.symm
  exact ⟨hv, hv ▸ (liouville k).2.2⟩

end
end NCPoly.Graph
