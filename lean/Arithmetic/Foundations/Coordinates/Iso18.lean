import Arithmetic.Foundations.Coordinates.Ranks18
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor ranks determine a spanning arrangement over a finite field

One-label probes give the label dimensions. Testing against the duals of
relation spaces then gives all the required dimensions of morphism spaces.
-/

namespace Maps18

open Module
open scoped TensorProduct
noncomputable section

variable {ι k E V W : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Change coordinates on the target, leaving the test labels fixed. -/
theorem tensor_transport (e : V ≃ₗ[k] W) (P : Subspace k V) (Q : Subspace k E) :
    (tensor P Q).map (TensorProduct.congr e (LinearEquiv.refl k E)).toLinearMap =
      tensor (P.map e.toLinearMap) Q := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | tmul x y =>
      exact ⟨(⟨e x.val, Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩ :
        P.map e.toLinearMap) ⊗ₜ[k] y, rfl⟩
    | add _ _ hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul x y =>
      obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp x.property
      refine Submodule.mem_map.mpr ⟨u ⊗ₜ[k] y.val, ⟨(⟨u, hu⟩ : P) ⊗ₜ[k] y, rfl⟩, ?_⟩
      change e.toLinearMap u ⊗ₜ[k] y.val = x.val ⊗ₜ[k] y.val
      rw [he]
    | add _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem joint_eq (A : ι → Subspace k V) (B : ι → Subspace k W) (Q : ι → Subspace k E)
    (e : V ≃ₗ[k] W) (he : ∀ i, (A i).map e.toLinearMap = B i) :
    joint A Q = joint B Q := by
  unfold joint
  rw [← (TensorProduct.congr e (LinearEquiv.refl k E)).finrank_map_eq, Submodule.map_iSup]
  have h : (⨆ i, (tensor (A i) (Q i)).map
      (TensorProduct.congr e (LinearEquiv.refl k E)).toLinearMap) =
      ⨆ i, tensor (B i) (Q i) :=
    iSup_congr fun i => by rw [tensor_transport, he i]
  rw [h]

/-- A test which uses a single label. -/
def singleTest (k : Type*) [Field k] [DecidableEq ι] (i : ι) (j : ι) : Subspace k k :=
  if j = i then ⊤ else ⊥

theorem joint_single [DecidableEq ι] (A : ι → Subspace k V) (i : ι) :
    joint A (singleTest k i) = finrank k (A i) := by
  have h : (⨆ j, tensor (A j) (singleTest k i j)).map (TensorProduct.rid k V).toLinearMap =
      A i := by
    rw [Submodule.map_iSup]
    apply le_antisymm
    · apply iSup_le
      rintro j _ ⟨_, ⟨z, rfl⟩, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero]
        exact (A i).zero_mem
      | tmul x y =>
        change y.val • x.val ∈ A i
        by_cases e : j = i
        · subst j
          exact (A i).smul_mem _ x.property
        · have hz : y.val = 0 := by
            simpa [singleTest, e] using y.property
          rw [hz, zero_smul]
          exact (A i).zero_mem
      | add _ _ hx hy =>
        rw [map_add, map_add]
        exact (A i).add_mem hx hy
    · intro x hx
      apply Submodule.mem_iSup_of_mem i
      refine Submodule.mem_map.mpr ⟨x ⊗ₜ[k] (1 : k), ?_, ?_⟩
      · exact ⟨(⟨x, hx⟩ : A i) ⊗ₜ[k] (⟨1, by simp [singleTest]⟩ : singleTest k i i), rfl⟩
      · exact one_smul k x
  unfold joint
  rw [← (TensorProduct.rid k V).finrank_map_eq, h]

end

universe u
variable {ι k V W : Type u} [Field k] [Finite k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Finite-field tensor rank classification of spanning, labelled arrangements. -/
theorem tensor_tests_iff (A : ι → Subspace k V) (B : ι → Subspace k W)
    (ha : (⨆ i, A i) = ⊤) (hb : (⨆ i, B i) = ⊤) :
    (∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E]
      (Q : ι → Subspace k E), joint A Q = joint B Q) ↔
      ∃ e : V ≃ₗ[k] W, ∀ i, (A i).map e.toLinearMap = B i := by
  constructor
  · intro h
    have hd (i : ι) : finrank k (A i) = finrank k (B i) := by
      rw [← joint_single, ← joint_single, h k (singleTest k i)]
    apply (bounded_tests_iff A B ha hb (le_max_left _ _) (le_max_right _ _)).mp
    intro E _ _ _ D hD _
    have h₁ := growkernel D A hD
    have h₂ := growkernel D B hD
    simp_rw [hd, h _ (test D)] at h₁
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  · rintro ⟨e, he⟩ E _ _ _ Q
    exact joint_eq A B Q e he

end Maps18
