import Arithmetic.Bases.Binary.RotaBinDefs
import Arithmetic.Bases.FinalRow.RotaFieldAtoms

/-!
# Partial alternation for two binary rows

A label of each of X and Y is held in slot zero and one respectively.
The fixed second basis Z need not be coordinate. Expanding its assignment
first produces the mixed projector forms on all compatible coordinate words.
-/
open Matrix Finset

namespace Rota.Field5.Binary
open Expansion
set_option maxRecDepth 5000

def support (z : ℕ) (i : Idx) : List Idx :=
  letters.filter (fun j ↦ j != i && z.testBit j.val)

def choices (z : Idx → ℕ) (p : Word) : List Word :=
  tuples (fun i ↦ support (z (p i)) i)

variable {F : Type*} [Field F]

def decodeBase (z : Idx → ℕ) : Mat F := Matrix.of (fun i j ↦ if (z j).testBit i.val then 1 else 0)

theorem box_second (a b x y c : Vec F) :
    box a b x y c = ∑ j, box a (coord j) x y c * b j := by
  let M : Mat F := Matrix.of ![a, 0, x, y, c]
  have he (u : Vec F) : Mᵀ.cramer u 1 = box a u x y c := by
    have hh : M.updateRow 1 u = Matrix.of ![a, u, x, y, c] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply M u 1).trans (congrArg Matrix.det hh)
  have hx : b = ∑ j, b j • coord j := by
    funext i
    simp [Finset.sum_apply, coord]
  calc
    _ = Mᵀ.cramer (∑ j, b j • coord j) 1 := by rw [← hx, he]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_comm])

theorem box_support (z : ℕ) (i : Idx) (x y c : Vec F) :
    box (coord i) (fun j ↦ if z.testBit j.val then 1 else 0) x y c =
    sumL (support z i) (fun j ↦ box (coord i) (coord j) x y c) := by
  rw [box_second, support, ← sumL_letters]
  trans sumL (letters.filter (fun j ↦ j != i && z.testBit j.val))
    (fun j ↦ box (coord i) (coord j) x y c * (if z.testBit j.val then 1 else 0))
  · symm
    apply sumL_filter
    intro j hj
    by_cases h : z.testBit j.val = true
    · have he : j = i := by simpa [h] using hj
      subst j
      apply mul_eq_zero_of_left
      exact Matrix.det_zero_of_row_eq (by decide : (0 : Idx) ≠ 1) rfl
    · simp [h]
  · unfold sumL
    congr 1
    apply List.map_congr_left
    intro j hj
    have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2
    simp [h.2]

noncomputable def onWord (w : Word) (X Y : Mat F) (s t : Perm) : Mat F :=
  Matrix.of (fun i j ↦ box (coord i) (coord (w i)) (column X (s i))
    (column Y (t i)) (coord j))

theorem det_onWord (w : Word) (X Y : Mat F) (s t : Perm) :
    (onWord w X Y s t).det =
    sumL (admissible id w) (fun h ↦ sumL (assignments id w h)
      (fun u ↦ raw id w h u X Y s t)) := by
  let f (h : Word) := (wordSign h : F) * ∏ i, onWord w X Y s t i (h i)
  have he (h : Word) : f h =
      sumL (assignments id w h) (fun u ↦ raw id w h u X Y s t) := by
    let U (i : Idx) := rowChoices i (w i) (h i)
    let g (i : Idx) (d : Pair) :=
      (rowSign i (w i) (h i) d : F) * X d.1 (s i) * Y d.2 (t i)
    have hg (i : Idx) : onWord w X Y s t i (h i) = sumL (U i) (g i) :=
      box_row _ _ _ _ _
    simp_rw [f, hg, ← sumL_tuples, ← sumL_mul_left]
    apply sumL_congr
    intro u
    simp only [g, prod_mul_distrib, raw, coef_eq, Int.cast_mul, Int.cast_prod, test, fstWord,
      sndWord, mul_assoc, id_eq]
  have hb (h : Word) (hn : ¬ allowed id w h = true) : f h = 0 := by
    obtain ⟨i, hi⟩ := disallowed hn
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    exact box_bad _ _ _ _ _ hi
  simp_rw [← he]
  rw [admissible, sumL_filter _ _ _ hb, sumL, permList_sum,
    ← Matrix.det_transpose, Matrix.det_apply']
  simp only [f, Matrix.transpose_apply, wordSign_perm]

theorem det_trial (z : Idx → ℕ) (p s t : Perm) (X Y : Mat F) :
    (trial 1 (decodeBase z) X Y 1 p s t).det =
    sumL (choices z p) (fun w ↦ (onWord w X Y s t).det) := by
  let f (h : Word) (w : Word) := (wordSign h : F) * ∏ i, onWord w X Y s t i (h i)
  have he (w : Word) : (onWord w X Y s t).det = sumL permList (fun h ↦ f h w) := by
    rw [sumL, permList_sum, ← Matrix.det_transpose, Matrix.det_apply']
    simp only [f, Matrix.transpose_apply, wordSign_perm]
  have hc {α β : Type} (l : List α) (r : List β) (g : α → β → F) :
      sumL l (fun a ↦ sumL r (g a)) = sumL r (fun b ↦ sumL l (fun a ↦ g a b)) := by
    induction l with
    | nil => simp [sumL]
    | cons a l ih => simp only [sumL_cons, ih, sumL_add]
  simp_rw [he]
  rw [hc (choices z p) permList (fun w h ↦ f h w), sumL, permList_sum, ← Matrix.det_transpose, Matrix.det_apply']
  apply sum_congr rfl
  intro h _
  let g (i j : Idx) :=
    box (coord i) (coord j) (column X (s i)) (column Y (t i)) (coord (h i))
  have hg (w : Word) : f h w = (wordSign h : F) * ∏ i, g i (w i) := rfl
  simp_rw [hg, sumL_mul_left, choices, sumL_tuples, wordSign_perm]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Matrix.transpose_apply, trial, Matrix.of_apply, column_one]
  exact box_support (z (p i)) i _ _ _

theorem forms_vanish {z : Idx → ℕ} {X Y : Mat F} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 (decodeBase z) X Y) (p : Perm) (a b : Idx) :
    sumL (choices z p) (fun w ↦ sumL (atoms id w 0 1)
      (Atom.value ((Frame.ofMatrix X hx).proj a) ((Frame.ofMatrix Y hy).proj b))) = 0 := by
  have hz := altern_zero 0 a 1 b (f := fun s t ↦ (trial 1 (decodeBase z) X Y 1 p s t).det)
    (fun s t ↦ by_contra (fun h ↦ hn ⟨1,p,s,t,h⟩))
  have hc (w h : Word) (u : Choices) :
      altern 0 a 1 b (raw id w h u X Y) =
      contribution id w h 0 1 u ((Frame.ofMatrix X hx).proj a) ((Frame.ofMatrix Y hy).proj b) *
      (X.det * Y.det) := contribution_eq id w h u hx hy 0 a 1 b 1
  simp_rw [det_trial, det_onWord, altern_sumL, hc, sumL_mul_right] at hz
  simp_rw [atoms_sum]
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hx hy)

end Rota.Field5.Binary
