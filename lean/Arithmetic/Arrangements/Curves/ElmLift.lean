import Arithmetic.Arrangements.Curves.ElmCoordinates
import Arithmetic.Arrangements.Curves.ElmExact

/-! Restriction surjectivity on all finite probes extends to every
finitely generated probe over a commutative affine algebra. -/
noncomputable section
namespace Elm.Affine
open Orbit Module LinearMap
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {A B C : Rep K} (S : Extn A B C) (x : Fin 3 → R)
  {V U : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
  [AddCommGroup U] [Module K U] [Module R U] [IsScalarTower K R U]

def act (L W : Type) [CommRing L] [AddCommGroup W] [Module R W]
    [Module L W] [SMulCommClass R L W] (i : Fin 3) : W →ₗ[L] W where
  toFun w := x i • w
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

abbrev Plane (B : Rep K) (D : Type) [AddCommGroup D] [Module K D] :=
  (B.S →ₗ[K] D) × (B.T →ₗ[K] D)
abbrev Target (A B : Rep K) (D : Type) [AddCommGroup D] [Module K D] :=
  (Fin 3 → B.S →ₗ[K] D) × Plane A D

def equations : Plane B V →ₗ[R] Target A B V where
  toFun w := (fun i => w.2.comp (B.arrow i) - x i • w.1, w.1.comp S.s, w.2.comp S.t)
  map_add' := by
    rintro ⟨p,q⟩ ⟨p',q'⟩
    refine Prod.ext (funext fun i => ?_) rfl
    change (q + q').comp (B.arrow i) - x i • (p+p') = _
    rw [add_comp,smul_add,add_sub_add_comm]
    rfl
  map_smul' := by
    rintro r ⟨p,q⟩
    refine Prod.ext (funext fun i => ?_) rfl
    change (r • q).comp (B.arrow i) - x i • (r • p) =
      r • (q.comp (B.arrow i) - x i • p)
    rw [smul_comp,smul_comm (x i),smul_sub]

def descend (π : V →ₗ[R] U) (l : Hom A (act x K V)) : Hom A (act x K U) :=
  ⟨((π.restrictScalars K).comp l.val.1,(π.restrictScalars K).comp l.val.2),fun i a => by
    change π (l.val.2 (A.arrow i a)) = x i • π (l.val.1 a)
    rw [l.property]
    exact map_smul π _ _⟩

def OnFinite (S : Extn A B C) (x : Fin 3 → R) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module K U] [Module R U] [IsScalarTower K R U]
    [Module.Finite K U], Function.Surjective (res (act x K U) S)

theorem approximate (h : OnFinite S x) (l : Hom A (act x K V)) (I : Ideal R)
    [Module.Finite K (V ⧸ (I • ⊤ : Submodule R V))] :
    ∃ w : Plane B V, equations S x w - (0,l.val) ∈ (I • ⊤ : Submodule R (Target A B V)) := by
  let N := (I • ⊤ : Submodule R V)
  let π := N.mkQ
  let Q := V ⧸ N
  obtain ⟨w,hw⟩ := h Q (descend x π l)
  obtain ⟨j,hj⟩ := (π.restrictScalars K).exists_rightInverse_of_surjective
    (range_eq_top.mpr N.mkQ_surjective)
  have hπ (u : Q) : π (j u) = u := LinearMap.congr_fun hj u
  refine ⟨(j.comp w.val.1,j.comp w.val.2),pair I ?_ (pair I ?_ ?_)⟩
  · refine many I _ (fun i => coordinates I _ (fun a => ?_))
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change π (j (w.val.2 (B.arrow i a)) - x i • j (w.val.1 a) - 0) = 0
    rw [sub_zero,map_sub,map_smul,hπ,hπ]
    exact sub_eq_zero.mpr (w.property i a)
  · apply coordinates
    intro a
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change π (j (w.val.1 (S.s a)) - l.val.1 a) = 0
    rw [map_sub,hπ,sub_eq_zero]
    exact congrArg (fun m => m.val.1 a) hw
  · apply coordinates
    intro b
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change π (j (w.val.2 (S.t b)) - l.val.2 b) = 0
    rw [map_sub,hπ,sub_eq_zero]
    exact congrArg (fun m => m.val.2 b) hw

variable [Algebra.FiniteType K R] [Module.Finite R V]

theorem lift (h : OnFinite S x) : Function.Surjective (res (act x K V) S) := by
  haveI := Algebra.FiniteType.isNoetherianRing K R
  haveI : Module.Finite R (A.S →ₗ[K] V) := finite_linear
  haveI : Module.Finite R (A.T →ₗ[K] V) := finite_linear
  haveI : Module.Finite R (B.S →ₗ[K] V) := finite_linear
  intro l
  obtain ⟨w,hw⟩ := solve (equations S x) (0,l.val) (fun m hm n => by
    haveI := finite_module (N:=V) K m n
    exact approximate S x h l (m ^ n))
  refine ⟨⟨w,?_⟩,Subtype.ext (congrArg Prod.snd hw)⟩
  intro i a
  have he : w.2.comp (B.arrow i) - x i • w.1 = 0 :=
    congrFun (congrArg Prod.fst hw) i
  exact LinearMap.congr_fun (sub_eq_zero.mp he) a

end Elm.Affine
