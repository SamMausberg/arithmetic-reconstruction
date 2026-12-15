import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Compactness for the real obstruction in NT

The observed blocks are continuous families of maps whose images are the
test spaces. The necessary rank tests are closed even if the unknown
matrix entries go to infinity. A compact parametrization by contractions
avoids choosing a frame or even fixing the exact rank of the quotient.
-/

namespace Incidence21
noncomputable section
open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def rk (a : F →L[ℝ] E) := finrank ℝ (LinearMap.range a.toLinearMap)

theorem closed_rank (n : ℕ) : IsClosed {a : F →L[ℝ] E | rk a ≤ n} := by
  have h := (isOpen_setOf_nat_le_rank (𝕜 := ℝ) (E := F) (F := E) (n+1)).isClosed_compl
  convert h using 1
  ext a
  change rk a ≤ n ↔ ¬ ↑(n+1 : ℕ) ≤ Module.rank ℝ (LinearMap.range a.toLinearMap)
  rw [← finrank_eq_rank, Nat.cast_le, not_le]
  exact Nat.lt_succ_iff.symm

variable {X I : Type*} [TopologicalSpace X]
variable {D : I → Type*} [∀ i, NormedAddCommGroup (D i)]
  [∀ i, NormedSpace ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)]

/-- A quotient can be represented by an endomorphism with the same
kernel. Its kernel contains the completed rows. -/
def feasible (p : ∀ i, X → (D i →L[ℝ] E)) (d : I → ℕ) (r : ℕ) (x : X) :=
  ∃ T : E →L[ℝ] E, finrank ℝ (LinearMap.ker T.toLinearMap) ≤ r ∧
    ∀ i, rk (T.comp (p i x)) ≤ d i

abbrev Ball (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ↥(Metric.closedBall (0 : E →L[ℝ] E) 1)

omit [TopologicalSpace X] in
theorem contraction (p : ∀ i, X → (D i →L[ℝ] E)) (d : I → ℕ) (r : ℕ) (x : X) :
    feasible p d r x ↔ ∃ P : Ball E, rk P.val ≤ r ∧
      ∀ i, rk (((ContinuousLinearMap.id ℝ E) - P.val).comp (p i x)) ≤ d i := by
  constructor
  · rintro ⟨T, hT, test⟩
    let S := LinearMap.ker T.toLinearMap
    have norm : ‖S.starProjection‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simpa using S.norm_starProjection_apply_le v
    refine ⟨⟨S.starProjection, by simpa [Metric.mem_closedBall]⟩, ?_, ?_⟩
    · change finrank ℝ (LinearMap.range S.starProjection.toLinearMap) ≤ r
      have e : LinearMap.range S.starProjection.toLinearMap = S := S.range_starProjection
      rw [e]
      exact hT
    · intro i
      let a := (T.comp (p i x)).toLinearMap
      let b := ((ContinuousLinearMap.id ℝ E - S.starProjection).comp (p i x)).toLinearMap
      have le : LinearMap.ker a ≤ LinearMap.ker b := by
        intro u hu
        change p i x u ∈ S at hu
        change p i x u - S.starProjection (p i x u) = 0
        rw [S.starProjection_eq_self_iff.mpr hu, sub_self]
      have h := finrank_mono le
      have t := test i
      change finrank ℝ (LinearMap.range a) ≤ d i at t
      change finrank ℝ (LinearMap.range b) ≤ d i
      have la := a.finrank_range_add_finrank_ker
      have lb := b.finrank_range_add_finrank_ker
      omega
  · rintro ⟨P, hP, test⟩
    refine ⟨ContinuousLinearMap.id ℝ E - P.val, ?_, test⟩
    apply le_trans _ hP
    apply finrank_mono
    intro u hu
    change u - P.val u = 0 at hu
    exact ⟨u, (sub_eq_zero.mp hu).symm⟩

theorem closed_tests (p : ∀ i, X → (D i →L[ℝ] E)) (hp : ∀ i, Continuous (p i))
    (d : I → ℕ) (r : ℕ) : IsClosed {x | feasible p d r x} := by
  letI : CompactSpace (Ball E) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E →L[ℝ] E) 1)
  let S : Set (X × Ball E) := {z | rk z.2.val ≤ r ∧
    ∀ i, rk ((ContinuousLinearMap.id ℝ E - z.2.val).comp (p i z.1)) ≤ d i}
  have h : IsClosed S := by
    simp only [S, Set.setOf_and, Set.setOf_forall]
    have hP : Continuous (fun z : X × Ball E => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine IsClosed.inter ((closed_rank r).preimage hP) (isClosed_iInter fun i => ?_)
    exact (closed_rank (d i)).preimage ((continuous_const.sub hP).clm_comp
      ((hp i).comp continuous_fst))
  convert isClosedMap_fst_of_compactSpace S h using 1
  ext x
  simp [S, contraction]

end
end Incidence21
