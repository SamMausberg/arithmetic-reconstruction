import Arithmetic.Bases.FinalRow.RotaFieldLists

/-!
# The coefficient choices for a trial row

With two ordinary labels and the testing vector prescribed, at most two
ordered pairs contribute to the determinant expansion. Their coefficients
are the signs of the corresponding coordinate words.
-/
open Matrix Finset

namespace Rota.Field5.Expansion

variable {K : Type*} [Field K]
set_option maxRecDepth 5000

def rowSign (a b c : Idx) (d : Pair) : ℤ := wordSign ![a, b, d.1, d.2, c]

def pairs : List Pair := letters.flatMap (fun i ↦ letters.map (Prod.mk i))

def rowChoices (a b c : Idx) : List Pair :=
  pairs.filter (fun d ↦ decide (rowSign a b c d ≠ 0))

def allowed (p q h : Word) : Bool :=
  letters.all (fun i ↦ decide (h i ≠ p i ∧ h i ≠ q i))

def assignments (p q h : Word) := tuples (fun i ↦ rowChoices (p i) (q i) (h i))

def coef (p q h : Word) (w : Choices) : ℤ :=
  wordSign h * rowSign (p 0) (q 0) (h 0) (w 0) * rowSign (p 1) (q 1) (h 1) (w 1) *
    rowSign (p 2) (q 2) (h 2) (w 2) * rowSign (p 3) (q 3) (h 3) (w 3) *
    rowSign (p 4) (q 4) (h 4) (w 4)

theorem coef_eq (p q h : Word) (w : Choices) :
    coef p q h w = wordSign h * ∏ i, rowSign (p i) (q i) (h i) (w i) := by
  simp only [coef, Fin.prod_univ_five, mul_assoc]

theorem box_left (a b x y c : Vec K) :
    box a b x y c = ∑ i, box a b (coord i) y c * x i := by
  let M : Mat K := Matrix.of ![a, b, 0, y, c]
  have he (u : Vec K) : Mᵀ.cramer u 2 = box a b u y c := by
    have hh : M.updateRow 2 u = Matrix.of ![a, b, u, y, c] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply M u 2).trans (congrArg Matrix.det hh)
  have hx : x = ∑ i, x i • coord i := by
    funext i
    simp [Finset.sum_apply, coord]
  calc
    _ = Mᵀ.cramer (∑ i, x i • coord i) 2 := by rw [← hx, he]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_comm])

theorem box_right (a b x y c : Vec K) :
    box a b x y c = ∑ i, box a b x (coord i) c * y i := by
  let M : Mat K := Matrix.of ![a, b, x, 0, c]
  have he (u : Vec K) : Mᵀ.cramer u 3 = box a b x u c := by
    have hh : M.updateRow 3 u = Matrix.of ![a, b, x, u, c] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply M u 3).trans (congrArg Matrix.det hh)
  have hy : y = ∑ i, y i • coord i := by
    funext i
    simp [Finset.sum_apply, coord]
  calc
    _ = Mᵀ.cramer (∑ i, y i • coord i) 3 := by rw [← hy, he]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_comm])

theorem box_coord (a b i j c : Idx) :
    box (coord a) (coord b) (coord i) (coord j) (coord c) = (rowSign a b c (i,j) : K) := by
  let w : Word := ![a,b,i,j,c]
  have he : Matrix.of ![coord a, coord b, coord i, coord j, coord c] =
      Matrix.of (fun k ↦ (coord (w k) : Vec K)) := by
    ext k l
    fin_cases k <;> rfl
  exact (congrArg Matrix.det he).trans (det_coord_rows w)

theorem box_row (a b c : Idx) (x y : Vec K) :
    box (coord a) (coord b) x y (coord c) =
      sumL (rowChoices a b c) (fun d ↦ (rowSign a b c d : K) * x d.1 * y d.2) := by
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
  have hz : rowSign a b c d = 0 := by simpa using hd
  rw [hz, Int.cast_zero, zero_mul, zero_mul]

theorem box_bad (a b c : Idx) (x y : Vec K) (hc : ¬ (c ≠ a ∧ c ≠ b)) :
    box (coord a) (coord b) x y (coord c) = 0 := by
  unfold box
  by_cases ha : c = a
  · subst c
    exact Matrix.det_zero_of_row_eq (by decide : (0 : Idx) ≠ 4) rfl
  have hb : c = b := not_not.mp (fun hn ↦ hc ⟨ha, hn⟩)
  subst c
  exact Matrix.det_zero_of_row_eq (by decide : (1 : Idx) ≠ 4) rfl

theorem disallowed {p q h : Word} (hn : ¬ allowed p q h = true) :
    ∃ i, ¬ (h i ≠ p i ∧ h i ≠ q i) := by
  by_contra! he
  exact hn (List.all_eq_true.mpr fun i _ ↦ decide_eq_true (he i))

end Rota.Field5.Expansion
