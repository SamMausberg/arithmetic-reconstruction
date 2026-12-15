import Arithmetic.Arrangements.Curves.ElmLift
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! A universal evaluation map turns pointwise surjectivity into a
splitting over the entire affine algebra. -/
noncomputable section
namespace Elm.Affine
open Orbit Module LinearMap
variable {R : Type} [CommRing R]

theorem finite_dual (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [IsNoetherianRing R] : Module.Finite R (V →ₗ[R] R) := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R V
  apply Module.Finite.of_injective (LinearMap.lcomp R R f)
  intro x y h
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := hf v
  exact LinearMap.congr_fun h w

theorem product {U V W : Type} [AddCommGroup U] [Module R U] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (i : U →ₗ[R] V) (p : V →ₗ[R] W)
    (s : W →ₗ[R] V) (hi : Function.Injective i) (he : ker p = range i)
    (hs : ∀ w, p (s w) = w) : Nonempty (V ≃ₗ[R] U × W) := by
  refine ⟨(LinearEquiv.ofBijective (i.coprod s) ⟨?_,?_⟩).symm⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,w⟩ h
    have hz : p (i u) = 0 := mem_ker.mp (he.symm ▸ (show i u ∈ range i from ⟨u,rfl⟩))
    change i u + s w = 0 at h
    have hw := congrArg p h
    rw [map_add,map_zero,hz,zero_add,hs] at hw
    subst w
    rw [map_zero,add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero _).symm)) rfl
  · intro v
    have hz : v - s (p v) ∈ ker p := mem_ker.mpr (by rw [map_sub,hs,sub_self])
    rw [he] at hz
    obtain ⟨u,hu⟩ := hz
    exact ⟨(u,p v),show i u + s (p v) = v from by rw [hu,sub_add_cancel]⟩

variable {K : Type} [Field K] [Algebra K R]
  {A B C : Rep K} (S : Extn A B C) (x : Fin 3 → R)

abbrev H (x : Fin 3 → R) (A : Rep K) := Hom A (act x R R)
abbrev D (x : Fin 3 → R) (A : Rep K) := (H x A) →ₗ[R] R

theorem finite_H [IsNoetherianRing R] (A : Rep K) : Module.Finite R (H x A) := by
  haveI : Module.Finite R (A.S →ₗ[K] R) := finite_linear
  haveI : Module.Finite R (A.T →ₗ[K] R) := finite_linear
  infer_instance

def universal (A : Rep K) : Hom A (act x K (D x A)) :=
  ⟨( { toFun := fun a => { toFun := fun m => m.val.1 a
                           map_add' := by intros; rfl
                           map_smul' := by intros; rfl }
       map_add' := fun a b => LinearMap.ext fun m => map_add m.val.1 a b
       map_smul' := fun r a => LinearMap.ext fun m => map_smul m.val.1 r a },
     { toFun := fun a => { toFun := fun m => m.val.2 a
                           map_add' := by intros; rfl
                           map_smul' := by intros; rfl }
       map_add' := fun a b => LinearMap.ext fun m => map_add m.val.2 a b
       map_smul' := fun r a => LinearMap.ext fun m => map_smul m.val.2 r a }),
   fun i a => LinearMap.ext fun m => m.property i a⟩

def specialize (m : Hom B (act x K (D x A))) : H x A →ₗ[R] H x B where
  toFun w := ⟨(
    { toFun := fun b => m.val.1 b w
      map_add' := fun a b => LinearMap.congr_fun (map_add m.val.1 a b) w
      map_smul' := fun r b => LinearMap.congr_fun (map_smul m.val.1 r b) w },
    { toFun := fun b => m.val.2 b w
      map_add' := fun a b => LinearMap.congr_fun (map_add m.val.2 a b) w
      map_smul' := fun r b => LinearMap.congr_fun (map_smul m.val.2 r b) w }),
    fun i a => LinearMap.congr_fun (m.property i a) w⟩
  map_add' u v := Subtype.ext (Prod.ext (LinearMap.ext fun b => map_add (m.val.1 b) u v)
    (LinearMap.ext fun b => map_add (m.val.2 b) u v))
  map_smul' r v := Subtype.ext (Prod.ext (LinearMap.ext fun b => map_smul (m.val.1 b) r v)
    (LinearMap.ext fun b => map_smul (m.val.2 b) r v))

theorem is_section (m : Hom B (act x K (D x A))) (hm : res (act x K (D x A)) S m = universal x A) :
    ∀ w : H x A, res (act x R R) S (specialize (A:=A) (B:=B) x m w) = w := by
  intro w
  refine Subtype.ext (Prod.ext (LinearMap.ext fun a => ?_) (LinearMap.ext fun b => ?_))
  · exact congrArg (fun u => u.val.1 a w) hm
  · exact congrArg (fun u => u.val.2 b w) hm

theorem d_finite [Algebra.FiniteType K R] (A : Rep K) : Module.Finite R (D x A) := by
  haveI := Algebra.FiniteType.isNoetherianRing K R
  haveI : Module.Finite R (H x A) := finite_H x A
  exact finite_dual (R:=R) (H x A)

theorem as_product {V W : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
    [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower K R W]
    (X : Fin 3 → V →ₗ[R] W) (s : Hom A X →ₗ[R] Hom B X) (hs : ∀ w, res X S (s w) = w) :
    Nonempty (Hom B X ≃ₗ[R] Hom C X × Hom A X) :=
  product (R:=R) (U:=Hom C X) (V:=Hom B X) (W:=Hom A X)
    (inj X S) (res X S) s (inj_injective X S) (ker_res X S) hs

theorem splitting (m : Hom B (act x K (D x A))) (hm : res (act x K (D x A)) S m = universal x A) :
    Nonempty (H x B ≃ₗ[R] H x C × H x A) := by
  exact as_product (R:=R) (V:=R) (W:=R) S (act x R R) (specialize (A:=A) (B:=B) x m)
    (is_section S x m hm)

theorem split [Algebra.FiniteType K R] (h : OnFinite S x) :
    Nonempty (H x B ≃ₗ[R] H x C × H x A) := by
  letI := d_finite x A
  have surj : Function.Surjective (res (act x K (D x A)) S) :=
    Elm.Affine.lift (K:=K) (R:=R) (V:=D x A) S x h
  exact (surj (universal x A)).elim (splitting S x)

end Elm.Affine
