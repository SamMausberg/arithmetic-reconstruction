import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open Module Polynomial

/-! Finite jets detect linear solvability over any affine algebra. -/
noncomputable section
namespace Elm.Affine
open LinearMap TensorProduct
variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module.Finite A N] [IsNoetherianRing A]

theorem intersect (z : N) (h : ∀ (m : Ideal A), m.IsMaximal → ∀ n : ℕ,
    z ∈ (m ^ n • ⊤ : Submodule A N)) : z = 0 := by
  by_contra hz
  let I : Ideal A := ker (toSpanSingleton A N z)
  have hn : I ≠ ⊤ := by
    intro ht
    have hu : (1 : A) • z = 0 := show (1 : A) ∈ I from ht.symm ▸ Submodule.mem_top
    exact hz ((one_smul A z).symm.trans hu)
  obtain ⟨m,hm,hl⟩ := I.exists_le_maximal hn
  obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff z).mp (by rw [Submodule.mem_iInf]; exact h m hm)
  have hd : 1 - r.val ∈ I := show (1 - r.val) • z = 0 from by rw [sub_smul,hr,one_smul,sub_self]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa only [sub_add_cancel] using m.add_mem (hl hd) r.property))

omit [Module.Finite A N] [IsNoetherianRing A] in
theorem transport (f : M →ₗ[A] N) {x : M} {I : Ideal A}
    (hx : x ∈ (I • ⊤ : Submodule A M)) : f x ∈ (I • ⊤ : Submodule A N) := by
  have h : f x ∈ Submodule.map f (I • ⊤ : Submodule A M) := ⟨x,hx,rfl⟩
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

theorem solve (f : M →ₗ[A] N) (y : N) (h : ∀ (m : Ideal A), m.IsMaximal → ∀ n : ℕ,
    ∃ x, f x - y ∈ (m ^ n • ⊤ : Submodule A N)) : ∃ x, f x = y := by
  apply LinearMap.mem_range.mp
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply intersect (A:=A)
  intro m hm n
  obtain ⟨x,hx⟩ := h m hm n
  have he := transport (LinearMap.range f).mkQ hx
  have hz : (LinearMap.range f).mkQ (f x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  rw [map_sub,hz,zero_sub,Submodule.neg_mem_iff] at he
  exact he

variable (K : Type) [Field K] [Algebra K A] [Algebra.FiniteType K A]

omit [IsNoetherianRing A] in
theorem finite_jet (m : Ideal A) [m.IsMaximal] (n : ℕ) : Module.Finite K (A ⧸ m ^ n) := by
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  rw [Algebra.finite_iff_isIntegral_and_finiteType]
  refine ⟨⟨?_⟩,inferInstance⟩
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (m ^ n) z
  obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R:=K) (Ideal.Quotient.mkₐ K m x)
  rw [← aeval_def,aeval_algHom_apply] at he
  refine ⟨p^n,hp.pow n,?_⟩
  rw [← aeval_def,aeval_algHom_apply,map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow
    (Ideal.Quotient.eq_zero_iff_mem.mp he) n)

omit [IsNoetherianRing A] in
theorem finite_module [Module K N] [IsScalarTower K A N]
    (m : Ideal A) [m.IsMaximal] (n : ℕ) :
    Module.Finite K (N ⧸ (m ^ n • ⊤ : Submodule A N)) := by
  haveI := finite_jet K m n
  haveI : Module.Finite K (TensorProduct A (A ⧸ m ^ n) N) :=
    Module.Finite.trans (A ⧸ m ^ n) _
  exact Module.Finite.equiv ((quotTensorEquivQuotSMul N (m ^ n)).restrictScalars K)

end Elm.Affine
