import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
A single operator killed by a nonzero polynomial of degree d splits into
invariant cyclic blocks, each of dimension at most d. We record the
coordinate maps as well, so the bound is usable for tensor tests.
-/
noncomputable section
namespace RankFour
open Module Polynomial
open scoped Matrix

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem quotient_bound {q p : K[X]} (hp : p ≠ 0)
    (h : ∀ w : K[X] ⧸ Ideal.span {q}, p • w = 0) :
    finrank K (K[X] ⧸ Ideal.span {q}) ≤ p.natDegree := by
  rw [finrank_quotient_span_eq_natDegree]
  apply Polynomial.natDegree_le_of_dvd _ hp
  rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
  have he := h (Submodule.Quotient.mk (1 : K[X]))
  rw [←Submodule.Quotient.mk_smul,smul_eq_mul,mul_one,Ideal.Quotient.mk_eq_mk] at he
  exact he

def chart (K : Type) [Field K] (W : Type) [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] : W ≃ₗ[K] (Fin (finrank K W) → K) :=
  (Module.finBasis K W).equivFun

def action {W : Type} [AddCommGroup W] [Module K W] [Module K[X] W]
    [IsScalarTower K K[X] W] (e : W ≃ₗ[K] (Fin (finrank K W) → K)) :=
  (e.conj (Algebra.lsmul K K W (X : K[X]))).toMatrix'

theorem action_apply {W : Type} [AddCommGroup W] [Module K W] [Module K[X] W]
    [IsScalarTower K K[X] W] (e : W ≃ₗ[K] (Fin (finrank K W) → K)) (w : W) :
    (action e) *ᵥ e w = e ((X : K[X]) • w) := by
  rw [action,LinearMap.toMatrix'_mulVec]
  simp [LinearEquiv.conj_apply]

structure Split (T : End K V) (n : ℕ) where
  ι : Type
  [finite : Fintype ι]
  r : ι → ℕ
  small : ∀ i, r i ≤ n
  block : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K
  change : V ≃ₗ[K] ∀ i, Fin (r i) → K
  law : ∀ v i, block i *ᵥ (change v i) = change (T v) i

attribute [instance] Split.finite

set_option maxHeartbeats 700000 in
theorem split [FiniteDimensional K V] (T : End K V) (p : K[X]) (hp : p ≠ 0)
    (h : aeval T p = 0) : Nonempty (Split T p.natDegree) := by
  classical
  have ht : IsTorsion K[X] (AEval' T) := AEval.isTorsion_of_aeval_eq_zero h hp
  obtain ⟨ι,f,g,_,k,⟨e⟩⟩ := equiv_directSum_of_isTorsion ht
  let W := fun i => K[X] ⧸ Ideal.span {g i ^ k i}
  let E : AEval' T ≃ₗ[K[X]] (∀ i, W i) :=
    e.trans (DirectSum.linearEquivFunOnFintype _ ι W)
  let F := (AEval'.of T).trans (E.restrictScalars K)
  have hF (v : V) (i : ι) : F (T v) i = (X : K[X]) • F v i := by
    change E (AEval'.of T (T v)) i = _
    rw [←AEval'.X_smul_of,map_smul]
    rfl
  have hz (v : V) : p • F v = 0 := by
    change p • E (AEval'.of T v) = _
    rw [←map_smul,←AEval.of_aeval_smul,h,zero_smul,map_zero,map_zero]
  have hs (i : ι) : Function.Surjective (fun v => F v i) := by
    intro w
    exact ⟨F.symm (Pi.single i w),by simp⟩
  haveI hfin (i : ι) : FiniteDimensional K (W i) :=
    FiniteDimensional.of_surjective ((LinearMap.proj i).comp F.toLinearMap) (hs i)
  let L (i : ι) : W i ≃ₗ[K] (Fin (finrank K (W i)) → K) :=
    chart K (W i)
  refine ⟨⟨ι,fun i => finrank K (W i),?_,fun i => action (L i),
    F.trans (LinearEquiv.piCongrRight L),?_⟩⟩
  · intro i
    apply quotient_bound hp
    intro w
    obtain ⟨v,rfl⟩ := hs i w
    exact congrFun (hz v) i
  · intro v i
    change action (L i) *ᵥ L i (F v i) = L i (F (T v) i)
    rw [action_apply,hF]

end RankFour
