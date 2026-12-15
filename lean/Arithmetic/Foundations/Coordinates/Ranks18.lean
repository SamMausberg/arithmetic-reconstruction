import Arithmetic.Foundations.Coordinates.Maps18
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The relation space and the rank of a tensor test

The test space is the dual of the kernel of the summation map. We first
describe its tensor test in coordinates as a space of maps on relations.
-/

namespace Maps18

open Module
open scoped TensorProduct

noncomputable section

variable {ι k E V : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]

section Relations

variable [Fintype ι] [DecidableEq ι]
  (D : ι → Subspace k E) (A : ι → Subspace k V)

/-- The sum map from the external direct sum of the source labels. -/
def total : (∀ i, D i) →ₗ[k] E :=
  LinearMap.lsum k (fun i => D i) k (fun i => (D i).subtype)

theorem total_single (i : ι) (x : D i) : total D (Pi.single i x) = x.val :=
  LinearMap.lsum_piSingle k (fun j => D j) k (fun j => (D j).subtype) i x

theorem total_range (hD : (⨆ i, D i) = ⊤) : LinearMap.range (total D) = ⊤ := by
  apply top_unique
  rw [← hD]
  apply iSup_le
  exact fun i x hx => ⟨Pi.single i ⟨x, hx⟩, total_single D i ⟨x, hx⟩⟩

/-- Relations among the labelled source spaces. -/
abbrev rel := LinearMap.ker (total D)

/-- Send a tuple of local maps to its sum on the external direct sum. -/
def assemble : (∀ i, D i →ₗ[k] A i) →ₗ[k] (∀ i, D i) →ₗ[k] V :=
  (LinearMap.lsum k (fun i => D i) k).toLinearMap.comp
    (LinearMap.pi fun i => (LinearMap.compRight (S := k) (A i).subtype).comp (LinearMap.proj i))

theorem assemble_single (f : ∀ i, D i →ₗ[k] A i) (i : ι) (x : D i) :
    assemble D A f (Pi.single i x) = (f i x).val :=
  LinearMap.lsum_piSingle k (fun j => D j) k
    (fun j => (A j).subtype.comp (f j)) i x

/-- Restrict the sum of the local maps to the space of relations. -/
def probe : (∀ i, D i →ₗ[k] A i) →ₗ[k] rel D →ₗ[k] V :=
  (LinearMap.lcomp k V (rel D).subtype).comp (assemble D A)

/-- Restrict a single ambient map to the labels. -/
def localize : hom D A →ₗ[k] (∀ i, D i →ₗ[k] A i) where
  toFun f i := f.val.restrict (f.property i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem assemble_localize (f : hom D A) :
    assemble D A (localize D A f) = f.val.comp (total D) := by
  apply LinearMap.pi_ext
  intro i x
  rw [assemble_single, LinearMap.comp_apply, total_single]
  rfl

theorem localize_injective (hD : (⨆ i, D i) = ⊤) :
    Function.Injective (localize D A) := by
  intro f g h
  have e := congrArg (assemble D A) h
  rw [assemble_localize, assemble_localize] at e
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.mp (total_range D hD) y
  exact LinearMap.congr_fun e x

/-- Vanishing on all relations is exactly the condition for gluing local maps. -/
theorem probe_kernel (hD : (⨆ i, D i) = ⊤) :
    LinearMap.ker (probe D A) = LinearMap.range (localize D A) := by
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := (total D).exists_rightInverse_of_surjective (total_range D hD)
    let g := (assemble D A f).comp s
    have hg (y : ∀ i, D i) : g (total D y) = assemble D A f y := by
      have hz : s (total D y) - y ∈ rel D := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (LinearMap.congr_fun hs (total D y))
      have e := LinearMap.congr_fun (LinearMap.mem_ker.mp hf) ⟨_, hz⟩
      change assemble D A f (s (total D y) - y) = 0 at e
      rw [map_sub] at e
      exact sub_eq_zero.mp e
    have hi (i : ι) (x : D i) : g x.val = (f i x).val := by
      have e := hg (Pi.single i x)
      rw [total_single, assemble_single] at e
      exact e
    have h : g ∈ hom D A := by
      intro i x hx
      exact (hi i ⟨x, hx⟩).symm ▸ (f i ⟨x, hx⟩).property
    exact ⟨⟨g, h⟩, funext fun i => LinearMap.ext fun x => Subtype.ext (hi i x)⟩
  · rintro ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    change assemble D A (localize D A g) x.val = 0
    rw [assemble_localize, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]

/-- Rank-nullity in the representation by maps on the space of relations. -/
theorem probe_rank [FiniteDimensional k E] [FiniteDimensional k V]
    (hD : (⨆ i, D i) = ⊤) :
    finrank k (LinearMap.range (probe D A)) + finrank k (hom D A) =
      ∑ i, finrank k (A i) * finrank k (D i) := by
  have ht := (probe D A).finrank_range_add_finrank_ker
  rw [probe_kernel D A hD, ← (LinearEquiv.ofInjective _ (localize_injective D A hD)).finrank_eq,
    finrank_pi_fintype] at ht
  refine ht.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [finrank_linearMap, Nat.mul_comm]

end Relations

section Tensors

variable {W U : Type*} [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- The tensor product of two subspaces, viewed in the ambient tensor product. -/
def tensor (P : Subspace k V) (Q : Subspace k W) : Subspace k (V ⊗[k] W) :=
  LinearMap.range (TensorProduct.map P.subtype Q.subtype)

/-- A presentation of a test label need not be injective. -/
theorem tensor_range (P : Subspace k V) (q : U →ₗ[k] W) :
    tensor P (LinearMap.range q) = LinearMap.range (TensorProduct.map P.subtype q) := by
  let t := TensorProduct.map (LinearMap.id : P →ₗ[k] P) q.rangeRestrict
  have hs : LinearMap.range t = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x y =>
      obtain ⟨u, hu⟩ := y.property
      have e : q.rangeRestrict u = y := Subtype.ext hu
      exact ⟨x ⊗ₜ[k] u, by unfold t; rw [TensorProduct.map_tmul, e]; rfl⟩
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
  have e : (TensorProduct.map P.subtype (LinearMap.range q).subtype).comp t =
      TensorProduct.map P.subtype q := by
    apply TensorProduct.ext'
    intro x y
    rfl
  unfold tensor
  rw [← e, LinearMap.range_comp_of_range_eq_top _ hs]

/-- Contraction sends a pure tensor v ⊗ f to the rank-one map x ↦ f(x)v. -/
def contract (k V E : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup E] [Module k E] : V ⊗[k] Dual k E →ₗ[k] E →ₗ[k] V :=
  TensorProduct.lift LinearMap.smulRightₗ.flip

theorem contract_tmul (v : V) (f : Dual k E) (x : E) :
    contract k V E (v ⊗ₜ[k] f) x = f x • v := rfl

theorem contract_range [FiniteDimensional k E] :
    LinearMap.range (contract k V E) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro g
  let b := finBasis k E
  refine ⟨∑ i, g (b i) ⊗ₜ[k] (b.coord i), ?_⟩
  apply LinearMap.ext
  intro x
  rw [map_sum, LinearMap.sum_apply]
  simp only [contract_tmul, Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]

def contraction (k V E : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E] [FiniteDimensional k V] :
    V ⊗[k] Dual k E ≃ₗ[k] E →ₗ[k] V :=
  LinearEquiv.ofBijective (contract k V E) (by
    letI : Module.Finite k (V ⊗[k] Dual k E) :=
      Module.Finite.of_basis ((finBasis k V).tensorProduct (finBasis k (Dual k E)))
    have hs := LinearMap.range_eq_top.mp (contract_range (k := k) (V := V) (E := E))
    have ed : finrank k (V ⊗[k] Dual k E) = finrank k (E →ₗ[k] V) := by
      rw [finrank_tensorProduct, Subspace.dual_finrank_eq, finrank_linearMap, Nat.mul_comm]
    have hi := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
      (V := V ⊗[k] Dual k E) (V₂ := E →ₗ[k] V) ed (f := contract k V E)
    exact ⟨hi.mpr hs, hs⟩)

end Tensors

section Blocks

variable [Fintype ι] [DecidableEq ι] (D : ι → Subspace k E) (A : ι → Subspace k V)

/-- Project a relation to its component at a single label. -/
def coord (i : ι) : rel D →ₗ[k] D i := (LinearMap.proj i).comp (rel D).subtype

/-- The dual images form the test arrangement. -/
def test (i : ι) : Subspace k (Dual k (rel D)) := LinearMap.range (coord D i).dualMap

/-- The part of the probe coming from one label. -/
def block (i : ι) : (D i →ₗ[k] A i) →ₗ[k] rel D →ₗ[k] V :=
  (probe D A).comp (LinearMap.single k (fun j => D j →ₗ[k] A j) i)

theorem block_apply (i : ι) (f : D i →ₗ[k] A i) (x : rel D) :
    block D A i f x = (f (coord D i x)).val := by
  have e : assemble D A (Pi.single i f) =
      (A i).subtype.comp (f.comp (LinearMap.proj i)) := by
    apply LinearMap.pi_ext
    intro j y
    rw [assemble_single]
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]
  exact LinearMap.congr_fun e x.val

theorem probe_range :
    LinearMap.range (probe D A) = ⨆ i, LinearMap.range (block D A i) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have eq : (∑ i, Pi.single i (f i)) = f := Finset.univ_sum_single f
    rw [← eq, map_sum]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mem_iSup_of_mem i ⟨f i, rfl⟩
  · apply iSup_le
    rintro i _ ⟨f, rfl⟩
    exact ⟨Pi.single i f, rfl⟩


/-- The image of each tensor label under contraction is the corresponding block. -/
theorem tensor_block [FiniteDimensional k E] (i : ι) :
    (tensor (A i) (test D i)).map (contract k V (rel D)) =
      LinearMap.range (block D A i) := by
  have e : (contract k V (rel D)).comp
        (TensorProduct.map (A i).subtype (coord D i).dualMap) =
      (block D A i).comp (contract k (A i) (D i)) := by
    apply TensorProduct.ext'
    intro x y
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, contract_tmul,
        LinearMap.dualMap_apply, LinearMap.comp_apply, block_apply, contract_tmul]
    rfl
  unfold test
  rw [tensor_range, ← LinearMap.range_comp, e,
      LinearMap.range_comp_of_range_eq_top _ contract_range]

/-- The joint dimension of the tensor arrangement. -/
def joint {W : Type*} [AddCommGroup W] [Module k W] (B : ι → Subspace k W) :=
  finrank k ↥(⨆ i, tensor (A i) (B i))

/-- The kernel identity for every field, with actual tensor subspaces.
No hypothesis of injectivity or pairwise independence of the test labels is used. -/
theorem growkernel [FiniteDimensional k E] [FiniteDimensional k V]
    (hD : (⨆ i, D i) = ⊤) :
    joint A (test D) + finrank k (hom D A) =
      ∑ i, finrank k (A i) * finrank k (D i) := by
  unfold joint
  rw [← (contraction k V (rel D)).finrank_map_eq, Submodule.map_iSup]
  change finrank k ↥(⨆ i, (tensor (A i) (test D i)).map (contract k V (rel D))) + _ = _
  have he : (⨆ i, (tensor (A i) (test D i)).map (contract k V (rel D))) =
      LinearMap.range (probe D A) := by
    rw [probe_range]
    exact iSup_congr (tensor_block D A)
  rw [he]
  exact probe_rank D A hD

end Blocks
end
end Maps18
