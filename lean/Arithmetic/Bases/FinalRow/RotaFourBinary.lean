import Arithmetic.Bases.FinalRow.RotaFourBits
import Arithmetic.Bases.FinalRow.RotaFourCert
import Arithmetic.Bases.FinalRow.RotaFourExpand

/-!
# A characteristic-two certificate for a universal prefix

Multiply each trial by the chosen degree-one monomials in each column.
Summing over the two orderings gives, term by term, products of minors
of quadratic evaluations. The binary certificate leaves exactly the
two determinants of squares.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4.Binary

variable {K : Type*} [Field K]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem words_ok : terms.map Prod.fst = trialWords := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem signs_ok : terms.all (fun z ↦ decide (z.2 = 1 ∨ z.2 = -1)) = true := by
  decide +kernel

theorem det_list (h2 : (2 : K) = 0) (X Y : Mat K) (s t : Perm) :
    (trial 1 X Y 1 s t).det =
      sumL trialWords (fun w ↦ test X w.1 s * test Y w.2 t) := by
  rw [det_expand, ← words_ok, sumL_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have he : (z.2 : K) = 1 := by
    rcases of_decide_eq_true (List.all_eq_true.mp signs_ok z hz) with h | h
    · simp [h]
    rw [h]
    exact unit_one h2 (-1)
  rw [raw, he, one_mul]

theorem quad_det (h2 : (2 : K) = 0) (X : Mat K) (u x : Word) :
    (quad X u x).det = ∑ s : Perm, test X u s * test X x s := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [quad, Matrix.transpose_apply, Matrix.of_apply, unit_one h2, one_mul,
    prod_mul_distrib, test]

theorem sumL_sum {α : Type*} (l : List α) (f : α → Perm → K) :
    sumL l (fun a ↦ ∑ s, f a s) = ∑ s, sumL l (fun a ↦ f a s) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sumL_cons, ih, sum_add_distrib]

theorem block_eq (h2 : (2 : K) = 0) (X Y : Mat K) (b : Block) :
    sumL trialWords (fun w ↦ (quad X b.1 w.1).det * (quad Y b.2 w.2).det) =
      ∑ s : Perm, ∑ t : Perm,
        (test X b.1 s * test Y b.2 t) * (trial 1 X Y 1 s t).det := by
  simp only [quad_det h2, sum_mul_sum, sumL_sum, det_list h2, ← sumL_mul_left]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  apply sumL_congr
  intro w
  ring

theorem certificate_identity (h2 : (2 : K) = 0) (X Y : Mat K) :
    sumL multiplier (fun b ↦ ∑ s : Perm, ∑ t : Perm,
      (test X b.1 s * test Y b.2 t) * (trial 1 X Y 1 s t).det) = X.det ^ 2 * Y.det ^ 2 := by
  simp_rw [← block_eq h2]
  have he := congrArg (eval X Y) checked
  rw [eval_cert h2, target h2] at he
  exact he

theorem canonical (h2 : (2 : K) = 0) {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    Prefix 1 X Y := by
  by_contra hn
  have hz (s t : Perm) : (trial 1 X Y 1 s t).det = 0 :=
    by_contra (fun h ↦ hn ⟨1, s, t, h⟩)
  have he := certificate_identity h2 X Y
  apply mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)
  rw [← he]
  apply List.sum_eq_zero
  intro k hk
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
  simp [hz]

end Rota.Field4.Binary
