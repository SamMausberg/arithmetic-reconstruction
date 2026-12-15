import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators

/-!
# Rank distance of shear bases

In the relative coordinates of the first basis, the second has
the form (w,e) ↦ (w + X e, e). Restrict to inputs (0,e). A
permutation cannot increase the number of nonzero coordinates.
Consequently agreement on that slice implies X e = 0.
This proves optimality against *all* reorderings over any field.
-/

noncomputable section
namespace Shear17
open Module LinearMap

variable {K W E : Type*} [Field K]

def injE (K W E : Type*) [Field K] : (E → K) →ₗ[K] (W ⊕ E → K) where
  toFun v := Sum.elim (fun _ => 0) v
  map_add' _ _ := by ext (i | i) <;> simp
  map_smul' _ _ := by ext (i | i) <;> simp

def injW (K W E : Type*) [Field K] : (W → K) →ₗ[K] (W ⊕ E → K) where
  toFun v := Sum.elim v (fun _ => 0)
  map_add' _ _ := by ext (i | i) <;> simp
  map_smul' _ _ := by ext (i | i) <;> simp

def projE (K W E : Type*) [Field K] : (W ⊕ E → K) →ₗ[K] (E → K) where
  toFun v i := v (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reorder (K : Type*) [Field K] (σ : Equiv.Perm (W ⊕ E)) :
    (W ⊕ E → K) →ₗ[K] (W ⊕ E → K) where
  toFun v i := v (σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X : (E → K) →ₗ[K] (W → K))

def shear : (W ⊕ E → K) →ₗ[K] (W ⊕ E → K) :=
  LinearMap.id + (injW K W E).comp (X.comp (projE K W E))

variable [Fintype W] [Fintype E]

theorem slice (σ : Equiv.Perm (W ⊕ E)) :
    ker ((shear X - reorder K σ).comp (injE K W E)) ≤ ker X := by
  classical
  intro v hv
  rw [mem_ker, comp_apply, sub_apply, sub_eq_zero] at hv
  let wt (x : K) : ℕ := if x = 0 then 0 else 1
  have H : (∑ i, wt ((shear X (injE K W E v)) i)) =
      ∑ i, wt ((injE K W E v) i) := by
    rw [hv]
    exact Equiv.sum_comp σ (fun i => wt ((injE K W E v) i))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at H
  have h₀ : ∑ i, wt (X v i) = 0 := by
    have h : wt 0 = 0 := by simp [wt]
    simpa [shear, injE, injW, projE, h] using H
  rw [mem_ker]
  funext i
  have hi := Finset.sum_eq_zero_iff.mp h₀ i (Finset.mem_univ i)
  simpa [wt] using hi

/-- Each permutation has cost at least rank X. -/
theorem lower (σ : Equiv.Perm (W ⊕ E)) :
    finrank K (range X) ≤ finrank K (range (shear X - reorder K σ)) := by
  let f := shear X - reorder K σ
  have h := Submodule.finrank_mono (slice X σ)
  have h₁ := finrank_range_add_finrank_ker X
  have h₂ := finrank_range_add_finrank_ker (f.comp (injE K W E))
  apply le_trans _ (Submodule.finrank_mono (range_comp_le_range (injE K W E) f))
  change finrank K (ker (f.comp (injE K W E))) ≤ _ at h
  omega

/-- The identity achieves the minimum. -/
theorem optimal :
    IsLeast (Set.range fun σ : Equiv.Perm (W ⊕ E) =>
      finrank K (range (shear X - reorder K σ))) (finrank K (range X)) := by
  constructor
  · refine ⟨1, le_antisymm ?_ (lower X 1)⟩
    have he : reorder K (1 : Equiv.Perm (W ⊕ E)) = LinearMap.id := rfl
    change finrank K (range (shear X - reorder K 1)) ≤ _
    rw [he, shear, add_sub_cancel_left, range_comp]
    exact le_trans (Submodule.finrank_map_le _ _)
      (Submodule.finrank_mono (range_comp_le_range _ _))
  · rintro _ ⟨σ, rfl⟩
    exact lower X σ

end Shear17
