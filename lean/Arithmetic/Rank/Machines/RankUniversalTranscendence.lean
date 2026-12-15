import Arithmetic.Rank.Machines.RankUniversalPolynomial
import Arithmetic.Rank.Machines.RankUniversalFactorial

/-!
One fixed matrix of integer noncommutative polynomials has the same
transcendental normalized rank infimum over every field.
-/
namespace RankUniversal
noncomputable section

theorem cost_algebraic {ι σ τ K : Type*} [Field K] [Fintype τ]
    (F : Matrix σ τ (NCPoly.Expr ι)) {x : ℝ} (h : x ∈ NCPoly.costs K F) :
    IsAlgebraic ℤ x := by
  obtain ⟨n,_,X,rfl⟩ := h
  rw [div_eq_mul_inv]
  exact (isAlgebraic_nat _).mul (isAlgebraic_nat _).inv

namespace Factorial
open Polynomial
open RankClock (γ reward_lt reward_approach reward_transcendental)

theorem reward_lub : IsLUB (Set.range p.reward) γ := by
  constructor
  · rintro _ ⟨k,rfl⟩
    rw [rewards]
    exact (reward_lt k).le
  · intro v hv
    by_contra! h
    obtain ⟨k,hk⟩ := reward_approach h
    rw [←rewards] at hk
    exact (not_lt_of_ge (hv (Set.mem_range_self k))) hk

def matrix := objective p

theorem infimum (K : Type*) [Field K] :
    IsGLB (NCPoly.costs K matrix) (5/4 - liouvilleNumber 4) ∧
    (5/4 - liouvilleNumber 4) ∉ NCPoly.costs K matrix ∧
    Transcendental ℤ (5/4 - liouvilleNumber 4) := by
  rw [show (5:ℝ)/4 - liouvilleNumber 4 = 1-γ by unfold γ; ring]
  exact ⟨(profile p K γ).mpr reward_lub,
    fun h => reward_transcendental (cost_algebraic matrix h),reward_transcendental⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1000 in
theorem size : Fintype.card (Letter Reg) = 39 ∧ Fintype.card (Failure Reg) = 74 ∧
    Fintype.card (Rows Reg) = 1779 ∧ Fintype.card Cols = 25 := by
  have h₁ : Fintype.card (Letter Reg) = 39 := by decide
  have h₂ : Fintype.card (Failure Reg) = 74 := by decide
  refine ⟨h₁,h₂,?_⟩
  norm_num [Rows,Cols,Copies,Eight,Quad,h₂]

end Factorial
end
end RankUniversal
