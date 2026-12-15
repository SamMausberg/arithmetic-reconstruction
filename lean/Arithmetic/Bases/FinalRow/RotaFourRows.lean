import Arithmetic.Bases.FinalRow.RotaFourLists

/-!
# Sparse expansion for the three-row trial in rank four
-/
open Matrix Finset

namespace Rota.Field4

variable {K : Type*} [Field K]
set_option maxRecDepth 5000

def rowSign (a c : Idx) (d : Pair) : ℤ := wordSign ![a, d.1, d.2, c]

def pairs : List Pair := letters.flatMap (fun i ↦ letters.map (Prod.mk i))

def rowChoices (a c : Idx) : List Pair :=
  pairs.filter (fun d ↦ decide (rowSign a c d ≠ 0))

def assignments (h : Word) := tuples (fun i ↦ rowChoices i (h i))

def coef (h : Word) (w : Choices) : ℤ :=
  wordSign h * rowSign 0 (h 0) (w 0) * rowSign 1 (h 1) (w 1) *
    rowSign 2 (h 2) (w 2) * rowSign 3 (h 3) (w 3)

theorem coef_eq (h : Word) (w : Choices) :
    coef h w = wordSign h * ∏ i, rowSign i (h i) (w i) := by
  simp only [coef, Fin.prod_univ_four, mul_assoc]

theorem box_left (a x y c : Vec K) :
    box a x y c = ∑ i, box a (coord i) y c * x i := by
  let M : Mat K := Matrix.of ![a, 0, y, c]
  have he (u : Vec K) : Mᵀ.cramer u 1 = box a u y c := by
    have hh : M.updateRow 1 u = Matrix.of ![a, u, y, c] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply M u 1).trans (congrArg Matrix.det hh)
  have hx : x = ∑ i, x i • coord i := by
    funext i
    simp [Finset.sum_apply, coord]
  calc
    _ = Mᵀ.cramer (∑ i, x i • coord i) 1 := by rw [← hx, he]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_comm])

theorem box_right (a x y c : Vec K) :
    box a x y c = ∑ i, box a x (coord i) c * y i := by
  let M : Mat K := Matrix.of ![a, x, 0, c]
  have he (u : Vec K) : Mᵀ.cramer u 2 = box a x u c := by
    have hh : M.updateRow 2 u = Matrix.of ![a, x, u, c] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply M u 2).trans (congrArg Matrix.det hh)
  have hy : y = ∑ i, y i • coord i := by
    funext i
    simp [Finset.sum_apply, coord]
  calc
    _ = Mᵀ.cramer (∑ i, y i • coord i) 2 := by rw [← hy, he]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_comm])

theorem box_coord (a i j c : Idx) :
    box (coord a) (coord i) (coord j) (coord c) = (rowSign a c (i,j) : K) := by
  let w : Word := ![a,i,j,c]
  have he : Matrix.of ![coord a, coord i, coord j, coord c] =
      Matrix.of (fun k ↦ (coord (w k) : Vec K)) := by
    ext k l
    fin_cases k <;> rfl
  exact (congrArg Matrix.det he).trans (det_coord_rows w)

theorem box_row (a c : Idx) (x y : Vec K) :
    box (coord a) x y (coord c) =
      sumL (rowChoices a c) (fun d ↦ (rowSign a c d : K) * x d.1 * y d.2) := by
  rw [rowChoices, sumL_filter]
  · simp only [pairs, sumL_flat, sumL_map, sumL_letters]
    rw [box_left]
    apply sum_congr rfl
    intro i _
    rw [box_right, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [box_coord]
    ring
  intro d hd
  have hz : rowSign a c d = 0 := by simpa using hd
  rw [hz, Int.cast_zero, zero_mul, zero_mul]

end Rota.Field4
