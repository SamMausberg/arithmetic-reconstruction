import Arithmetic.Bases.FinalRow.RotaFieldWords

/-!
# Sparse expansions by lists

All lists in the coefficient calculation carry multiplicities. The
length-five product expansion records a separate choice in each slot.
-/
open Matrix Finset

namespace Rota.Field5.Expansion

variable {K : Type*} [Field K] {α β : Type*}

abbrev Word := Idx → Idx
abbrev Pair := Idx × Idx
abbrev Choices := Idx → Pair

def letters : List Idx := [0, 1, 2, 3, 4]

theorem mem_letters (i : Idx) : i ∈ letters := by
  fin_cases i <;> simp [letters]

def tuples (U : Idx → List α) : List (Idx → α) :=
  (U 0).flatMap fun a ↦ (U 1).flatMap fun b ↦ (U 2).flatMap fun c ↦
  (U 3).flatMap fun d ↦ (U 4).map fun e ↦ ![a, b, c, d, e]

def sumL (l : List α) (f : α → K) := (l.map f).sum

theorem sumL_congr (l : List α) {f g : α → K} (h : ∀ a, f a = g a) :
    sumL l f = sumL l g := by rw [funext h]

@[simp] theorem sumL_nil (f : α → K) : sumL [] f = 0 := rfl

theorem sumL_cons (a : α) (l : List α) (f : α → K) :
    sumL (a :: l) f = f a + sumL l f := by simp [sumL]

theorem sumL_append (l m : List α) (f : α → K) :
    sumL (l ++ m) f = sumL l f + sumL m f := by simp [sumL]

theorem sumL_map (l : List α) (g : α → β) (f : β → K) :
    sumL (l.map g) f = sumL l (fun a ↦ f (g a)) := by simp [sumL, Function.comp_def]

theorem sumL_flat (l : List α) (g : α → List β) (f : β → K) :
    sumL (l.flatMap g) f = sumL l (fun a ↦ sumL (g a) f) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, sumL_append, ih, sumL_cons]

theorem sumL_filter (l : List α) (p : α → Bool) (f : α → K)
    (h : ∀ a, ¬ p a = true → f a = 0) :
    sumL (l.filter p) f = sumL l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, sumL_cons]
    split
    · rw [sumL_cons, ih]
    · rename_i hn
      rw [h a hn, zero_add, ih]

theorem sumL_mul_left (l : List α) (k : K) (f : α → K) :
    sumL l (fun a ↦ k * f a) = k * sumL l f := List.sum_map_mul_left _ _ _

theorem sumL_mul_right (l : List α) (k : K) (f : α → K) :
    sumL l (fun a ↦ f a * k) = sumL l f * k := List.sum_map_mul_right _ _ _

theorem sumL_add (l : List α) (f g : α → K) :
    sumL l (fun a ↦ f a + g a) = sumL l f + sumL l g := List.sum_map_add

theorem sumL_letters (f : Idx → K) : sumL letters f = ∑ i, f i := by
  simp [sumL, letters, Fin.sum_univ_five, add_assoc]

theorem sumL_tuples (U : Idx → List α) (f : Idx → α → K) :
    sumL (tuples U) (fun w ↦ ∏ i, f i (w i)) = ∏ i, sumL (U i) (f i) := by
  simp only [tuples, sumL_flat, sumL_map, Fin.prod_univ_five]
  change sumL (U 0) (fun a ↦ sumL (U 1) (fun b ↦ sumL (U 2) (fun c ↦
    sumL (U 3) (fun d ↦ sumL (U 4) (fun e ↦ f 0 a * f 1 b * f 2 c * f 3 d * f 4 e))))) = _
  simp only [sumL_mul_left, sumL_mul_right]

end Rota.Field5.Expansion
