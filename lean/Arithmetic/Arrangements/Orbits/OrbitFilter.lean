import Arithmetic.Arrangements.Orbits.OrbitTensor
import Mathlib.RingTheory.Ideal.Operations

/-!
Peel off one layer of a nilpotent ideal. All its simple quotients
have the constant matrices of the special point.
-/
noncomputable section
namespace Orbit
open Module
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {U : Type} [AddCommGroup U] [Module K U]

def Short.quotient (p : Submodule K U) (I : Type) :
    Short (p.subtype.compLeft I) (p.mkQ.compLeft I) where
  inj := fun f g h => funext fun x => Subtype.ext (congrFun h x)
  onto := by
    intro g
    choose f h using fun i => p.mkQ_surjective (g i)
    exact ⟨f,funext h⟩
  middle := by
    intro x
    constructor
    · intro h
      exact ⟨fun i => ⟨x i,(Submodule.Quotient.mk_eq_zero p).mp (congrFun h i)⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (Submodule.Quotient.mk_eq_zero p).mpr (y i).property

variable [Module R U] [IsScalarTower K R U]
  (P : Fin 3 → Matrix J I R) (A : Fin 3 → Matrix J I K)
  (m : Ideal R)
  (res : ∀ i j k, P i j k - algebraMap K R (A i j k) ∈ m)

def prev (m : Ideal R) (U : Type) [AddCommGroup U] [Module R U] :=
  m • (⊤ : Submodule R U)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem layer (v : U) (a : R) (b : K) (h : a - algebraMap K R b ∈ m) :
    ((prev m U).restrictScalars K).mkQ (a • v) =
    b • ((prev m U).restrictScalars K).mkQ v := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub,
    ← IsScalarTower.algebraMap_smul R b v, ← sub_smul]
  apply (Submodule.Quotient.mk_eq_zero ((prev m U).restrictScalars K)).mpr
  change _ ∈ m • (⊤ : Submodule R U)
  exact Submodule.smul_mem_smul h Submodule.mem_top

variable [Module.Finite K U]

instance prev_finite : Module.Finite K (prev m U) :=
  inferInstanceAs (Module.Finite K ((prev m U).restrictScalars K))

def peel : Extn (tensor K (prev m U) P) (tensor K U P)
    (tensor K (U ⧸ (prev m U).restrictScalars K) A) where
  s := ((prev m U).restrictScalars K).subtype.compLeft I
  t := ((prev m U).restrictScalars K).subtype.compLeft J
  j := ((prev m U).restrictScalars K).mkQ.compLeft I
  p := ((prev m U).restrictScalars K).mkQ.compLeft J
  source := Short.quotient _ _
  target := Short.quotient _ _
  left i x := by
    funext j
    change ((prev m U).restrictScalars K).subtype (∑ k, P i j k • x k) =
      ∑ k, P i j k • (x k).val
    rw [map_sum]
    rfl
  right i x := by
    funext j
    change ((prev m U).restrictScalars K).mkQ (∑ k, P i j k • x k) =
      ∑ k, A i j k • ((prev m U).restrictScalars K).mkQ (x k)
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => layer m (x k) _ _ (res i j k)


omit [Fintype I] [Fintype J] [DecidableEq I] [Module K U] [IsScalarTower K R U] [Module.Finite K U] in
theorem lower (n : ℕ) (h : ∀ a ∈ m^(n+1), ∀ v : U, a • v = 0) :
    ∀ a ∈ m^n, ∀ v : prev m U, a • v = 0 := by
  intro a ha v
  apply Subtype.ext
  change a • v.val = 0
  refine Submodule.smul_induction_on (I := m) (N := (⊤ : Submodule R U))
    (p := fun x => a • x = 0) v.property ?_ ?_
  · intro b hb w _
    rw [←mul_smul]
    exact h _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb) _
  · intro x y hx hy
    rw [smul_add,hx,hy,zero_add]

include res in
theorem filtered (n : ℕ) (h : ∀ a ∈ m^n, ∀ v : U, a • v = 0) :
    Pre (cl (tensor K U P)) (finrank K U • cl (matrixRep A)) := by
  induction n generalizing U with
  | zero =>
    have h0 (v : U) : v = 0 := by
      simpa using h 1 (by simp) v
    have hi : (tensor K U P).Iso (tensor K U A) :=
      ⟨LinearEquiv.refl K _,LinearEquiv.refl K _,fun _ _ =>
        funext fun _ => (h0 _).trans (h0 _).symm⟩
    rw [cl_eq.mpr hi,cl_tensor]
    exact Pre.refl _
  | succ n ih =>
    have hi := ih (U := prev m U) (lower m n h)
    have he := Pre.split (peel (U := U) P A m res)
    have eq := ((prev m U).restrictScalars K).finrank_quotient_add_finrank
    rw [cl_tensor] at he
    apply he.trans
    rw [←eq,add_nsmul,add_comm]
    exact (Pre.refl _).add hi

end Orbit
