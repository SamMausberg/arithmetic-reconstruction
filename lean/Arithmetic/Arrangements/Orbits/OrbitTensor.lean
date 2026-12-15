import Arithmetic.Arrangements.Orbits.OrbitMatrix

/-!
Matrix actions with coefficients in a module. Each copy of the scalar
space contributes one copy of the representation in the constant case.
-/
noncomputable section
namespace Orbit
open Module
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def act (K U : Type) [Field K] [Algebra K R] [AddCommGroup U] [Module K U]
    [Module R U] [IsScalarTower K R U] (A : Matrix J I R) : (I → U) →ₗ[K] J → U where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by funext i; simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A i j) • (c • x j) = c • ((A i j) • x j)
    rw [← IsScalarTower.algebraMap_smul R c (x j),smul_comm,
      IsScalarTower.algebraMap_smul]

def tensor (K U : Type) [Field K] [Algebra K R] [AddCommGroup U] [Module K U]
    [Module R U] [IsScalarTower K R U] [Module.Finite K U]
    (A : Fin 3 → Matrix J I R) : Rep K where
  S := I → U
  T := J → U
  arrow i := act K U (A i)

def coordinates [Module.Finite K U] (I : Type) :
    (I → U) ≃ₗ[K] (Fin (finrank K U) → I → K) where
  toFun x l i := (finBasis K U).equivFun (x i) l
  invFun y i := (finBasis K U).equivFun.symm (fun l => y l i)
  left_inv x := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv y := by
    funext l i
    simp only [LinearEquiv.apply_symm_apply]
  map_add' x y := by funext l i; simp only [Pi.add_apply,map_add]
  map_smul' c x := by funext l i; simp only [RingHom.id_apply,Pi.smul_apply,map_smul]

theorem cl_tensor (A : Fin 3 → Matrix J I K) (U : Type)
    [AddCommGroup U] [Module K U] [Module.Finite K U] :
    cl (tensor K U A) = finrank K U • cl (matrixRep A) := by
  rw [←cl_batch,cl_eq]
  refine ⟨coordinates I,coordinates J,fun i x => ?_⟩
  funext l j
  change (finBasis K U).equivFun (∑ k, A i j k • x k) l =
    ∑ k, A i j k * (finBasis K U).equivFun (x k) l
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by simp only [map_smul,Pi.smul_apply,smul_eq_mul]

def constant (R : Type) [CommRing R] [Algebra K R] (A : Fin 3 → Matrix J I K) :=
  fun i => (A i).map (algebraMap K R)

variable [Module R U] [IsScalarTower K R U]
omit [Fintype J] [DecidableEq I] in
theorem const_act (A : Fin 3 → Matrix J I K) (i : Fin 3) :
    act K U (constant R A i) = act K U (A i) := by
  ext x j
  exact Finset.sum_congr rfl fun k _ => IsScalarTower.algebraMap_smul R _ _

end Orbit
