import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Summing the derivatives along a Jordan chain

Index the columns by 1 through k. Both endpoint conditions are
essential. The equations for the moving columns are hypotheses.
-/
namespace Chains22
open Finset Matrix
variable {K I J : Type*} [Field K] [Fintype I]

theorem step (Z W : Matrix J I K) (H M dH dM : Matrix I I K)
    (V Y dV dY : Matrix I J K)
    (derivative : dH * Y + H * dY = dM * (Y + V) + M * (dY + dV))
    (left : Z * H = Z * M + W * M) :
    Z * dH * Y - Z * dM * (Y+V) = Z * M * dV - W * M * dY := by
  have eq := congrArg (fun T : Matrix I J K => Z * T) derivative
  change Z * _ = Z * _ at eq
  rw [Matrix.mul_add, Matrix.mul_add Z (dM * _), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc Z H, left, Matrix.add_mul, ← Matrix.mul_assoc Z dM,
    ← Matrix.mul_assoc Z M, Matrix.mul_add (Z * M)] at eq
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact add_right_cancel (b := Z * M * dY) (by
    calc
      _ = Z * dH * Y + (Z * M * dY + W * M * dY) := by abel
      _ = _ := eq
      _ = _ := by abel)

theorem cancel_derivatives (k : ℕ) (A B F : ℕ → Matrix J J K)
    (first : F 0 = 0) (last : F k = 0)
    (eq : ∀ i < k, A i - B i = F i - F (i+1)) :
    ∑ i ∈ range k, A i = ∑ i ∈ range k, B i := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range k, (F i - F (i+1)) :=
      sum_congr rfl (fun i h => eq i (mem_range.mp h))
    _ = F 0 - F k := sum_range_sub' F k
    _ = 0 := by rw [first, last, sub_self]

end Chains22
