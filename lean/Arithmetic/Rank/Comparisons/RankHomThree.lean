import Arithmetic.Rank.Comparisons.RankHomOrder

/-!
Reduction to three arrows. The first two arrows impose a chain of
relations on test vectors. The last one reads all original coefficients.
All three arrows have binary entries for binary input data.
-/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {R : Type*} [Zero R] [One R] {K : Type*} [Field K]
  {U Y Z : Type} {m : ℕ}

abbrev Ports (m : ℕ) := Fin (m+1)

def lift (A : Ports m → Matrix U U R) : Fin 3 → Matrix (U × Ports m) (U × Ports m) R :=
  fun t => Matrix.of fun p q =>
    if t = 0 then (if p.1 = q.1 ∧ p.2.val = q.2.val+1 then 1 else 0)
    else if t = 1 then (if p = q ∧ p.2 ≠ 0 then 1 else 0)
    else if p.2 = 0 then A q.2 p.1 q.1 else 0

theorem lift_cast (A : Ports m → Matrix U U ℤ) :
    cast K (lift A) = lift (cast K A) := by
  funext t
  ext i j
  unfold cast lift
  simp only [Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp

variable [Fintype U] [Fintype Y] [Fintype Z]
  (T : Fin 3 → Matrix Y Z K) (A : Ports m → Matrix U U K)

def chain (m : ℕ) (T : Fin 3 → Matrix Y Z K) :
    Submodule K (Ports m → Z → K) where
  carrier := {x | ∀ i : Fin m, (T 0).mulVecLin (x i.castSucc) +
    (T 1).mulVecLin (x i.succ) = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply,map_add,add_add_add_comm
      ((T 0).mulVecLin (x i.castSucc)) _ ((T 1).mulVecLin (x i.succ)),hx i,hy i,zero_add]
  smul_mem' := by
    intro c x hx i
    simp only [Pi.smul_apply,map_smul,← smul_add,hx i,smul_zero]

omit [Fintype U] [Fintype Y] [Fintype Z] in
theorem lift_succ_entry (u v : U) (i : Fin m) (j : Ports m) (y : Y) (z : Z) :
    pencil (lift A) T ((u,i.succ),y) ((v,j),z) =
      (if u = v ∧ i.castSucc = j then T 0 y z else 0) +
      (if u = v ∧ i.succ = j then T 1 y z else 0) := by
  unfold pencil lift
  have hj : i.val = j.val ↔ i.castSucc = j := by rw [Fin.ext_iff]; rfl
  simp [Fin.sum_univ_three,hj,ite_mul,Prod.ext_iff]

omit [Fintype U] [Fintype Y] [Fintype Z] in
theorem lift_zero_entry (u v : U) (j : Ports m) (y : Y) (z : Z) :
    pencil (lift A) T ((u,0),y) ((v,j),z) = A j u v * T 2 y z := by
  unfold pencil lift
  simp [Fin.sum_univ_three]

def component (x : (U × Ports m) × Z → K) (u : U) (j : Ports m) (z : Z) :=
  x ((u,j),z)

omit [Fintype Y] in
theorem lift_succ (x : (U × Ports m) × Z → K) (u : U) (i : Fin m) (y : Y) :
    (pencil (lift A) T).mulVecLin x ((u,i.succ),y) =
      ((T 0).mulVecLin (component x u i.castSucc) +
       (T 1).mulVecLin (component x u i.succ)) y := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    lift_succ_entry,add_mul,ite_mul,Finset.sum_add_distrib,component,ite_and]

omit [Fintype Y] in
theorem lift_zero (x : (U × Ports m) × Z → K) (u : U) (y : Y) :
    (pencil (lift A) T).mulVecLin x ((u,0),y) =
      ∑ v, ∑ j, A j u v * (T 2).mulVecLin (component x v j) y := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    lift_zero_entry,component,mul_assoc,Finset.mul_sum]

end
end RankHom.Three
