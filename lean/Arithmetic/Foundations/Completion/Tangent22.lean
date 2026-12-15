import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Projecting a differentiated matrix identity

The matrices may be over a Laurent series field. The inputs to
`sparse_normal` are the product rule and the two kernel equations.
The conclusion displays one simple term per possible edit.
`common_projection` uses a *single* pair of outer projections,
although the lifts may be different at each middle index.
-/

namespace Tangent22
open Matrix
variable {K I J R U V B : Type*} [Field K]

section Normal
variable [Fintype I] [Fintype J] [Fintype R]

theorem normal (P dP : Matrix I R K) (Q dQ : Matrix R J K)
    (D E : Matrix I J K) (X : Matrix U I K) (Y : Matrix J V K)
    (rule : D = dP * Q + P * dQ + E)
    (left : X * P = 0) (right : Q * Y = 0) :
    X * D * Y = X * E * Y := by
  rw [rule, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc X P, left,
    Matrix.zero_mul, add_zero, Matrix.add_mul, Matrix.mul_assoc X (dP * Q),
    Matrix.mul_assoc dP, right, Matrix.mul_zero, Matrix.mul_zero, zero_add]

theorem sparse_normal (P : Matrix I R K) (Q : Matrix R J K)
    (dP : B → Matrix I R K) (dQ : B → Matrix R J K)
    (D E : B → Matrix I J K) (X : Matrix U I K) (Y : Matrix J V K)
    (S : Finset (I × J)) (rule : ∀ b, D b = dP b * Q + P * dQ b + E b)
    (left : X * P = 0) (right : Q * Y = 0)
    (support : ∀ b i j, (i,j) ∉ S → E b i j = 0) (b : B) (u : U) (v : V) :
    (X * D b * Y) u v = ∑ e ∈ S, X u e.1 * Y e.2 v * E b e.1 e.2 := by
  classical
  rw [normal P (dP b) Q (dQ b) _ _ X Y (rule b) left right,
      Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun i j => X u i * (E b i j * Y j v))]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) ?_ ?_
  · intro e he
    rw [support b _ _ (Finset.mem_sdiff.mp he).2, zero_mul, mul_zero]
  · intro e _
    ring

end Normal

section Projection
variable [Fintype I] [Fintype J] [Fintype R]

theorem common_projection (P : Matrix U I K) (Q : Matrix J V K)
    (X : Matrix I R K) (Y : Matrix R J K)
    (A : Matrix U R K) (B' : Matrix R V K)
    (liftX : ∀ j u, ∑ i, P u i * X i j = A u j)
    (liftY : ∀ j v, ∑ k, Y j k * Q k v = B' j v) :
    P * (X * Y) * Q = A * B' := by
  have hX : P * X = A := by ext u j; exact liftX j u
  have hY : Y * Q = B' := by ext j v; exact liftY j v
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY]

end Projection
end Tangent22
