import Arithmetic.Rank.Pairs.RankTwistJet

/-!
Extract the radical terms with a common multiplier. R and R² satisfy
different cubics. Multiplying the second cubic by the first variable
matches their first derivatives. The common multiplier may lose rank
in some characteristics, but its square is never zero.
-/
noncomputable section
namespace RankTwist
open Matrix RankLoop Orbit.Radical
open scoped Kronecker

section
variable {T : Type} [Mul T] [Add T] [Sub T] [OfNat T 1]

def f (X : T) := X*X*X-X-1
def g (Y : T) := Y*Y*Y-Y*Y-Y*Y+Y-1
def gap (X Y : T) := (Y-X)*(X+1)-1
def j (X Y : T) := X * g Y

end

variable {K D : Type} [Field K]

def coeff (K : Type) [Field K] : Coeff K := root K 1 + root K 1 + root K 1 - 1

theorem coeff_sq (K : Type) [Field K] : (coeff K * coeff K) 0 0 = 1 := by
  simp [coeff,root,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

theorem coeff_pos (K : Type) [Field K] : 0 < (coeff K * coeff K).rank := by
  apply RankRatio.rank_positive
  intro hz
  have h₁ := coeff_sq K
  rw [hz,Matrix.zero_apply] at h₁
  exact zero_ne_one h₁

theorem rr (K : Type) [Field K] : root K 0 * root K 0 = root K 1 := by
  ext i k; rw [Matrix.mul_apply,Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [root]
theorem rs (K : Type) [Field K] : root K 0 * root K 1 = root K 0 + 1 := by
  ext i k; rw [Matrix.mul_apply,Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [root]
theorem sr (K : Type) [Field K] : root K 1 * root K 0 = root K 0 + 1 := by
  ext i k; rw [Matrix.mul_apply,Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [root]
theorem ss (K : Type) [Field K] : root K 1 * root K 1 = root K 0 + root K 1 := by
  ext i k; rw [Matrix.mul_apply,Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [root]

namespace Jet
def x (K : Type) [Field K] : Jet K := ⟨root K 0,1,0,0,0,0⟩
def y (K : Type) [Field K] : Jet K := ⟨root K 1,0,1,0,0,0⟩

theorem fc (K : Type) [Field K] : (f (x K)).c = 0 := by
  simp [f,x,rr,sr]

theorem gc (K : Type) [Field K] : (g (y K)).c = 0 := by
  simp [g,y,ss,Matrix.add_mul,rs]

theorem hc (K : Type) [Field K] : (gap (x K) (y K)).c = 0 := by
  simp [gap,x,y,Matrix.mul_add,Matrix.sub_mul,sr,rr]

theorem jc (K : Type) [Field K] : (j (x K) (y K)).c = 0 := by
  simp [j,gc]

theorem fa (K : Type) [Field K] : (f (x K)).a = coeff K := by
  simp [f,x,coeff,Matrix.add_mul,rr]
  abel

theorem fb (K : Type) [Field K] : (f (x K)).b = 0 := by simp [f,x]
theorem ja (K : Type) [Field K] : (j (x K) (y K)).a = 0 := by
  rw [j,a_mul,gc]
  simp [g,y]

theorem jb (K : Type) [Field K] : (j (x K) (y K)).b = coeff K := by
  rw [j,b_mul,gc]
  simp [g,x,y,coeff,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,ss,rr,rs]
  abel

end Jet
end RankTwist
