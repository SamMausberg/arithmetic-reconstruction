import Arithmetic.Bases.FinalRow.RotaFourRows

/-! The signed list of all nonzero terms of the three-row trial. -/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4

variable {K : Type*} [Field K]
abbrev Signed := Block × ℤ

def signed (h : Word) (w : Choices) : Signed :=
  ((fun i ↦ (w i).1, fun i ↦ (w i).2), coef h w)

def terms : List Signed := permList.flatMap (fun h ↦ (assignments h).map (signed h))

def test (X : Mat K) (w : Word) (s : Perm) := ∏ i, X (w i) (s i)

def raw (z : Signed) (X Y : Mat K) (s t : Perm) :=
  (z.2 : K) * test X z.1.1 s * test Y z.1.2 t

theorem term_eq (X Y : Mat K) (s t : Perm) (h : Word) :
    (wordSign h : K) * (∏ i, trial 1 X Y 1 s t i (h i)) =
    sumL (assignments h) (fun w ↦ raw (signed h w) X Y s t) := by
  let U (i : Idx) := rowChoices i (h i)
  let f (i : Idx) (d : Pair) := (rowSign i (h i) d : K) * X d.1 (s i) * Y d.2 (t i)
  have he (i : Idx) : trial 1 X Y 1 s t i (h i) = sumL (U i) (f i) := by
    rw [trial, Matrix.of_apply, column_one, box_row]
    rfl
  simp_rw [he, ← sumL_tuples, ← sumL_mul_left]
  apply sumL_congr
  intro w
  simp only [f, prod_mul_distrib, raw, signed, coef_eq, Int.cast_mul, Int.cast_prod, test,
    mul_assoc]

theorem det_expand (X Y : Mat K) (s t : Perm) :
    (trial 1 X Y 1 s t).det = sumL terms (fun z ↦ raw z X Y s t) := by
  simp only [terms, sumL_flat, sumL_map, ← term_eq]
  rw [sumL, permList_sum, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, wordSign_perm]

end Rota.Field4
