import Arithmetic.Bases.FinalRow.RotaFieldCDet

/-! Factor the determinant into a minor on the pair and the cyclic
    product test on the triangle. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5.Coordinate

variable {K : Type*} [Field K]
set_option maxRecDepth 4000

lemma five_sparse (A : Mat K) (h₀ : A 0 0 = 0) (h₁ : A 0 1 = 0) (h₂ : A 0 2 = 0) :
    A.det = -(A 0 3) * (A.submatrix Fin.succ (3 : Idx).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Idx).succAbove).det := by
  rw [Matrix.det_succ_row_zero (n:=4),Fin.sum_univ_five,h₀,h₁,h₂]
  change (-1:K)^0 * 0 * _ + (-1)^1 * 0 * _ + (-1)^2 * 0 * _ + (-1)^3 * A 0 3 * _ +
    (-1)^4 * A 0 4 * _ = _
  ring

lemma four_sparse (A : Matrix (Fin 4) (Fin 4) K) (h₀ : A 0 0 = 0)
    (h₁ : A 0 1 = 0) (h₂ : A 0 2 = 0) :
    A.det = -(A 0 3) * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four,h₀,h₁,h₂]
  change (-1:K)^0 * 0 * _ + (-1)^1 * 0 * _ + (-1)^2 * 0 * _ + (-1)^3 * A 0 3 * _ = _
  ring

lemma three_sparse (A : Matrix (Fin 3) (Fin 3) K) (h₀ : A 0 2 = 0)
    (h₁ : A 1 0 = 0) (h₂ : A 2 1 = 0) :
    A.det = A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 := by
  rw [Matrix.det_fin_three,h₀,h₁,h₂]
  ring

lemma det_design (x y z w v : Vec K) :
    (design x y z w v).det = (x 3 * y 4 - x 4 * y 3) *
      (z 0 * w 1 * v 2 - z 1 * w 2 * v 0) := by
  let M := design x y z w v
  let A := M.submatrix Fin.succ (3 : Idx).succAbove
  let B := M.submatrix Fin.succ (4 : Idx).succAbove
  let C := A.submatrix Fin.succ (3 : Fin 4).succAbove
  let D := B.submatrix Fin.succ (3 : Fin 4).succAbove
  rw [five_sparse M rfl rfl rfl]
  rw [four_sparse A rfl rfl rfl,four_sparse B rfl rfl rfl]
  rw [three_sparse C rfl rfl rfl,three_sparse D rfl rfl rfl]
  change -(-x 4) * (-(y 3) * ((-z 1)*(-w 2)*(-v 0)+z 0*w 1*v 2)) +
    x 3 * (-(-y 4) * ((-z 1)*(-w 2)*(-v 0)+z 0*w 1*v 2)) = _
  ring

def bottom (X : Mat K) (p q : Idx) := X 3 p * X 4 q - X 4 p * X 3 q

def triangle (X : Mat K) (r s t : Idx) :=
  X 0 r * X 1 s * X 2 t - X 1 r * X 2 s * X 0 t

theorem split_det (X : Mat K) (π : Perm) :
    (trial 1 1 1 X row₀ row₁ row₂ π).det =
      bottom X (π 0) (π 1) * triangle X (π 2) (π 3) (π 4) := by
  rw [trial_design,det_design]
  rfl

end Rota.Field5.Coordinate
