import Arithmetic.Bases.FinalRow.RotaFieldRows
import Arithmetic.Bases.FinalRow.RotaFieldPermList

/-!
# Determinant expansion on coordinate row pairs

The ordinary rows p and q are permutations. An indexing word h selects
one term of the determinant of the trial. The assignments in this term
are words of five ordered pairs for the two exceptional rows.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Expansion

variable {K : Type*} [Field K]

def fstWord (w : Choices) : Word := fun i ↦ (w i).1
def sndWord (w : Choices) : Word := fun i ↦ (w i).2

def test (X : Mat K) (w : Word) (s : Perm) := ∏ i, X (w i) (s i)

def admissible (p q : Word) := permList.filter (allowed p q)

def raw (p q h : Word) (w : Choices) (X Y : Mat K) (s t : Perm) :=
  (coef p q h w : K) * test X (fstWord w) s * test Y (sndWord w) t

theorem term_eq (X Y : Mat K) (p q s t : Perm) (h : Word) :
    (wordSign h : K) * (∏ i, trial 1 1 X Y p q s t i (h i)) =
    sumL (assignments p q h) (fun w ↦ raw p q h w X Y s t) := by
  let U (i : Idx) := rowChoices (p i) (q i) (h i)
  let f (i : Idx) (d : Pair) :=
    (rowSign (p i) (q i) (h i) d : K) * X d.1 (s i) * Y d.2 (t i)
  have he (i : Idx) : trial 1 1 X Y p q s t i (h i) = sumL (U i) (f i) := by
    rw [trial, Matrix.of_apply, column_one, column_one, box_row]
    rfl
  simp_rw [he, ← sumL_tuples, ← sumL_mul_left]
  apply sumL_congr
  intro w
  simp only [f, prod_mul_distrib, raw, coef_eq, Int.cast_mul, Int.cast_prod, test, fstWord,
    sndWord, mul_assoc]

theorem bad_term (X Y : Mat K) (p q s t : Perm) (h : Word) (hn : ¬ allowed p q h = true) :
    (wordSign h : K) * (∏ i, trial 1 1 X Y p q s t i (h i)) = 0 := by
  obtain ⟨i, hi⟩ := disallowed hn
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ i)
  rw [trial, Matrix.of_apply, column_one, column_one]
  exact box_bad _ _ _ _ _ hi

theorem det_expand (X Y : Mat K) (p q s t : Perm) :
    (trial 1 1 X Y p q s t).det =
    sumL (admissible p q) (fun h ↦ sumL (assignments p q h) (fun w ↦ raw p q h w X Y s t)) := by
  simp_rw [← term_eq]
  rw [admissible, sumL_filter _ _ _ (bad_term X Y p q s t), sumL, permList_sum,
    ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, wordSign_perm]

set_option maxRecDepth 5000 in
theorem box_relabel (a b j : Idx) (x y : Vec K) (r : Perm) :
    box (coord a) (coord b) (x ∘ r) (y ∘ r) (coord j) =
    ((Equiv.Perm.sign r : ℤ) : K) * box (coord (r a)) (coord (r b)) x y (coord (r j)) := by
  let M : Mat K := Matrix.of ![coord (r a), coord (r b), x, y, coord (r j)]
  have he : Matrix.of ![coord a, coord b, x ∘ r, y ∘ r, coord j] = M.submatrix id r := by
    ext i k
    have h (d : Idx) : (coord d : Vec K) k = coord (r d) (r k) := by simp [coord]
    fin_cases i
    · exact h a
    · exact h b
    · rfl
    · rfl
    exact h j
  exact (congrArg Matrix.det he).trans (Matrix.det_permute' r M)

theorem trial_relabel (X Y : Mat K) (p q s t r : Perm) :
    trial 1 1 (X.submatrix r id) (Y.submatrix r id) p q s t = ((Equiv.Perm.sign r : ℤ) : K) •
    (trial 1 1 X Y (p.trans r) (q.trans r) s t).submatrix id r := by
  ext i j
  simp only [trial, Matrix.of_apply, column_one, Matrix.smul_apply, Matrix.submatrix_apply,
    id_eq, smul_eq_mul]
  exact box_relabel (p i) (q i) j (column X (s i)) (column Y (t i)) r

theorem failed_relabel {X Y : Mat K} (hn : ¬ Prefix 1 1 X Y) (p q s t r : Perm) :
    (trial 1 1 (X.submatrix r id) (Y.submatrix r id) p q s t).det = 0 := by
  have hz : (trial 1 1 X Y (p.trans r) (q.trans r) s t).det = 0 :=
    by_contra (fun h ↦ hn ⟨p.trans r, q.trans r, s, t, h⟩)
  rw [trial_relabel, Matrix.det_smul, Matrix.det_permute', hz, mul_zero, mul_zero]

end Rota.Field5.Expansion
