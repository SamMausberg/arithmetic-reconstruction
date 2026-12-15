import Arithmetic.Rank.Comparisons.RankHomThree

/-! The test induced on the chain's solution space. -/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {K : Type*} [Field K] {U Y Z P : Type} {m : ℕ}
  [Fintype Z] [Fintype P]
  {T : Fin 3 → Matrix Y Z K} (e : (P → K) ≃ₗ[K] chain m T)

def evaluate (i : Ports m) : (P → K) →ₗ[K] (Y → K) :=
  (T 2).mulVecLin.comp ((LinearMap.proj i).comp ((chain m T).subtype.comp e.toLinearMap))

def induced (i : Ports m) := (evaluate e i).toMatrix'

theorem induced_apply (i : Ports m) (x : P → K) :
    (induced e i).mulVecLin x = (T 2).mulVecLin ((e x).val i) :=
  congrArg (fun f : (P → K) →ₗ[K] (Y → K) => f x) (Matrix.toLin'_toMatrix' (evaluate e i))

def spread (U : Type) : (U × P → K) →ₗ[K] ((U × Ports m) × Z → K) where
  toFun x a := (e (fun p => x (a.1.1,p))).val a.1.2 a.2
  map_add' x y := by
    funext a
    have he := map_add e (fun p => x (a.1.1,p)) (fun p => y (a.1.1,p))
    exact congrArg (fun r : chain m T => r.val a.1.2 a.2) he
  map_smul' r x := by
    funext a
    exact congrArg (fun z : chain m T => z.val a.1.2 a.2)
      (map_smul e r (fun p => x (a.1.1,p)))

omit [Fintype P] in
theorem spread_inj : Function.Injective (spread e U) := by
  intro x y h
  funext ⟨u,p⟩
  have he : e (fun j => x (u,j)) = e (fun j => y (u,j)) := by
    apply Subtype.ext
    funext i z
    exact congrFun h ((u,i),z)
  exact congrFun (e.injective he) p

variable [Fintype U] (A : Ports m → Matrix U U K)

omit [Fintype P] in
theorem spread_chain (x : U × P → K) (u : U) (i : Fin m) (y : Y) :
    (pencil (lift A) T).mulVecLin (spread e U x) ((u,i.succ),y) = 0 := by
  rw [lift_succ]
  exact congrFun ((e (fun p => x (u,p))).property i) y

theorem spread_value (x : U × P → K) (u : U) (y : Y) :
    (pencil (lift A) T).mulVecLin (spread e U x) ((u,0),y) =
    (pencil A (induced e)).mulVecLin x (u,y) := by
  rw [lift_zero]
  change (∑ v, ∑ j, A j u v * (T 2).mulVecLin ((e (fun p => x (v,p))).val j) y) = _
  simp_rw [← induced_apply]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,pencil,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]

omit [Fintype P] in
theorem spread_preimage (x : (U × Ports m) × Z → K)
    (hx : x ∈ ker (pencil (lift A) T).mulVecLin) : ∃ a, spread e U a = x := by
  have he (u : U) : component x u ∈ chain m T := by
    intro i
    funext y
    rw [← lift_succ T A]
    exact congrFun (mem_ker.mp hx) ((u,i.succ),y)
  let a (p : U × P) := e.symm ⟨component x p.1,he p.1⟩ p.2
  refine ⟨a,?_⟩
  funext ⟨⟨u,i⟩,z⟩
  exact congrArg (fun r : chain m T => r.val i z)
    (e.apply_symm_apply (⟨component x u,he u⟩ : chain m T))

end
end RankHom.Three
