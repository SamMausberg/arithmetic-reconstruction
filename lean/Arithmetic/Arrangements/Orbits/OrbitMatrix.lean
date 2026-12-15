import Arithmetic.Arrangements.Orbits.OrbitRelation

/-! Coordinates on a quiver and finite direct sums. -/
noncomputable section
namespace Orbit
open Virtual
variable {K : Type} [Field K] {I J L M : Type}
  [Fintype I] [Fintype J] [Fintype L] [Fintype M] [DecidableEq I] [DecidableEq L]

def matrixRep (A : Fin 3 → Matrix J I K) : Rep K where
  S := I → K
  T := J → K
  arrow i := Matrix.toLin' (A i)

def splitCoord (K I J : Type) [Field K] :
    ((I ⊕ J) → K) ≃ₗ[K] (I → K) × (J → K) where
  toFun x := (x ∘ Sum.inl,x ∘ Sum.inr)
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cl_plus (A : Fin 3 → Matrix J I K) (B : Fin 3 → Matrix M L K) :
    cl (matrixRep (plus A B)) = cl (matrixRep A) + cl (matrixRep B) := by
  rw [←cl_both,cl_eq]
  refine ⟨splitCoord _ _ _,splitCoord _ _ _,fun i x => ?_⟩
  change splitCoord _ _ _ ((Matrix.fromBlocks (A i) 0 0 (B i)).mulVec x) =
    ((A i).mulVec (x ∘ Sum.inl), (B i).mulVec (x ∘ Sum.inr))
  rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,zero_add,add_zero]
  rfl

variable {X : Type} [AddCommGroup X] [Module K X]

def separate (K X : Type) [Field K] [AddCommGroup X] [Module K X] (n : ℕ) :
    (Fin (n+1) → X) ≃ₗ[K] X × (Fin n → X) where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv x := by funext i; cases i using Fin.cases <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def batch (A : Rep K) (n : ℕ) : Rep K where
  S := Fin n → A.S
  T := Fin n → A.T
  arrow i := {
    toFun := fun x j => A.arrow i (x j)
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }

def noCoord (K X : Type) [Field K] [AddCommGroup X] [Module K X] :
    (Fin 0 → X) ≃ₗ[K] (Fin 0 → K) where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _

theorem cl_batch (A : Rep K) (n : ℕ) : cl (batch A n) = n • cl A := by
  induction n with
  | zero =>
    rw [zero_smul]
    apply (cl_eq (B := Rep.empty K)).mpr
    exact ⟨noCoord _ _,noCoord _ _,fun _ _ => rfl⟩
  | succ n ih =>
    rw [succ_nsmul,add_comm (n • cl A),← ih,←cl_both,cl_eq]
    exact ⟨separate _ _ n,separate _ _ n,fun _ _ => rfl⟩

def rotate (K I L : Type) [Field K] : (I × L → K) ≃ₗ[K] (L → I → K) where
  toFun x l i := x (i,l)
  invFun y p := y p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cl_copies (A : Fin 3 → Matrix J I K) (n : ℕ) :
    cl (matrixRep (copies (Fin n) A)) = n • cl (matrixRep A) := by
  rw [←cl_batch,cl_eq]
  refine ⟨rotate _ _ _,rotate _ _ _,fun i x => ?_⟩
  funext j k
  change ((copies (Fin n) A i).mulVec x) (k,j) = (A i).mulVec (fun r => x (r,j)) k
  simp [Matrix.mulVec,dotProduct,copies,Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,ite_mul]

end Orbit
