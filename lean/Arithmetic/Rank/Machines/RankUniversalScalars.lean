import Arithmetic.Rank.Profiles.NCBlocks
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Regular representation for finite extensions. Every normalized rank of a
matrix of integer noncommutative polynomials over a finite extension
already occurs over the original field.
-/
namespace NCPoly
open Module LinearMap
noncomputable section

variable {ι σ τ K E : Type*} [Field K] [Field E] [Algebra K E]
  {n m : ℕ}

def represent (e : (Fin n → E) ≃ₗ[K] (Fin m → K)) :
    End E (Fin n → E) →+* End K (Fin m → K) where
  toFun f := e.toLinearMap.comp ((f.restrictScalars K).comp e.symm.toLinearMap)
  map_zero' := by ext x i; simp
  map_one' := by ext x i; simp
  map_add' f g := by ext x i; simp
  map_mul' f g := by ext x i; simp [End.mul_apply]

theorem represent_apply (e : (Fin n → E) ≃ₗ[K] (Fin m → K))
    (f : End E (Fin n → E)) (x : Fin n → E) : represent e f (e x) = e (f x) := by
  simp [represent]

theorem represented_rank [Fintype τ] (e : (Fin n → E) ≃ₗ[K] (Fin m → K))
    (F : Matrix σ τ (Expr ι)) (X : ι → Matrix (Fin n) (Fin n) E) :
    NCPoly.rank F (matrices (represent e ∘ actions X)) = finrank K E * NCPoly.rank F X := by
  let L := blockOp (fun i j => NCPoly.eval (actions X) (F i j))
  let M := blockOp (fun i j => NCPoly.eval (represent e ∘ actions X) (F i j))
  let a : (τ → Fin n → E) ≃ₗ[K] (τ → Fin m → K) := LinearEquiv.piCongrRight (fun _ => e)
  let b : (σ → Fin n → E) ≃ₗ[K] (σ → Fin m → K) := LinearEquiv.piCongrRight (fun _ => e)
  have he : b.toLinearMap.comp (L.restrictScalars K) = M.comp a.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    change e (L x i) = M (a x) i
    unfold L M
    rw [blockOp_apply,blockOp_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← NCPoly.map_eval]
    exact (represent_apply e _ _).symm
  have hr := congrArg LinearMap.range he
  rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ a.range] at hr
  rw [block_eval_rank,block_eval_rank,actions_matrices]
  change finrank K (LinearMap.range M) = finrank K E * finrank E (LinearMap.range L)
  rw [←hr,LinearEquiv.finrank_map_eq,LinearMap.range_restrictScalars,finrank_mul_finrank]
  rfl

theorem finite_extension_costs (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Fintype τ] (F : Matrix σ τ (Expr ι)) :
    NCPoly.costs E F ⊆ NCPoly.costs K F := by
  rintro v ⟨n,hn,X,rfl⟩
  have hp : 0 < finrank K E := Module.finrank_pos
  let m := finrank K E * n
  have he : finrank K (Fin n → E) = finrank K (Fin m → K) := by
    rw [←finrank_mul_finrank K E (Fin n → E),finrank_pi,finrank_pi,
      Fintype.card_fin,Fintype.card_fin]
  let e := LinearEquiv.ofFinrankEq _ _ he
  refine ⟨m,Nat.mul_pos hp hn,matrices (represent e ∘ actions X),?_⟩
  rw [represented_rank]
  unfold m
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_pos.mpr hp).ne']

end
end NCPoly
