import Arithmetic.Bases.FinalRow.RotaFieldAlt
import Mathlib.Tactic.Ring

/-! A kernel-computable word sign, including zero for a repeated
    coordinate. This gives the expansion of a single projector row. -/
open Matrix Function
namespace Rota.Field5

def signFactor (i j : Idx) : ℤ := if i = j then 0 else if i < j then 1 else -1

def wordSign (w : Idx → Idx) : ℤ :=
  signFactor (w 0) (w 1) * signFactor (w 0) (w 2) * signFactor (w 0) (w 3) *
  signFactor (w 0) (w 4) * signFactor (w 1) (w 2) * signFactor (w 1) (w 3) *
  signFactor (w 1) (w 4) * signFactor (w 2) (w 3) * signFactor (w 2) (w 4) *
  signFactor (w 3) (w 4)

lemma wordSign_product (w : Idx → Idx) :
    wordSign w = ∏ j, ∏ i ∈ Finset.Iio j, signFactor (w i) (w j) := by
  have h₀ : Finset.Iio (0 : Idx) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Idx) = {0} := by decide
  have h₂ : Finset.Iio (2 : Idx) = {0,1} := by decide
  have h₃ : Finset.Iio (3 : Idx) = {0,1,2} := by decide
  have h₄ : Finset.Iio (4 : Idx) = {0,1,2,3} := by decide
  rw [Fin.prod_univ_five,h₀,h₁,h₂,h₃,h₄,wordSign]
  simp +decide
  ring

theorem wordSign_perm (p : Perm) : wordSign p = (Equiv.Perm.sign p : ℤ) := by
  rw [wordSign_product,Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod]
  refine Finset.prod_congr rfl (fun j _ ↦ Finset.prod_congr rfl (fun i hi ↦ ?_))
  have hne := p.injective.ne (Finset.mem_Iio.mp hi).ne
  by_cases h : p i < p j <;> simp [signFactor,hne,h]

lemma wordSign_rep {w : Idx → Idx} {i j : Idx} (hi : i < j) (he : w i = w j) :
    wordSign w = 0 := by
  rw [wordSign_product]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hi) ?_
  simp [signFactor,he]

variable {K : Type*} [Field K]

theorem det_coord_rows (w : Idx → Idx) :
    (Matrix.of (fun i ↦ (coord (w i) : Vec K))).det = (wordSign w : K) := by
  by_cases hi : Injective w
  · let p := Equiv.ofBijective w (hi.bijective_of_nat_card_le (le_refl _))
    have he : Matrix.of (fun i ↦ (coord (w i) : Vec K)) =
        (1 : Mat K).submatrix p id := by
      ext i j
      rw [Matrix.submatrix_apply,Matrix.one_apply,Matrix.of_apply,coord]
      change (if j = w i then _ else _) = (if w i = j then _ else _)
      simp only [eq_comm (a := j) (b := w i)]
    have hp : wordSign w = (Equiv.Perm.sign p : ℤ) := wordSign_perm p
    rw [he,Matrix.det_permute,Matrix.det_one,mul_one,hp]
  obtain ⟨i,j,he,hne⟩ := not_injective_iff.mp hi
  have hh : wordSign w = 0 := hne.lt_or_gt.elim
    (fun h ↦ wordSign_rep h he) (fun h ↦ wordSign_rep h he.symm)
  rw [hh,Int.cast_zero]
  exact Matrix.det_zero_of_row_eq hne (congrArg coord he)

theorem rowProj_det (A : Mat K) (s : Idx) (w : Idx → Idx) :
    (rowProj A s w).det =
      ∑ j, (wordSign (Function.update w s j) : K) * A (w s) j := by
  let D : Mat K := Matrix.of (fun i ↦ coord (w i))
  have he : rowProj A s w = D.updateRow s (A (w s)) := by
    ext i j
    by_cases hi : i = s <;> simp [hi,rowProj,D,Matrix.updateRow_apply]
  have hj (j : Idx) : Dᵀ.cramer (coord j) s = (wordSign (Function.update w s j) : K) := by
    have hu : D.updateRow s (coord j) =
        Matrix.of (fun i ↦ coord (Function.update w s j i)) := by
      ext i k
      by_cases hi : i = s <;> simp [Matrix.updateRow_apply,hi,D,Function.update_apply]
    rw [Matrix.cramer_transpose_apply,hu,det_coord_rows]
  have hr : A (w s) = ∑ j, A (w s) j • coord j := by
    funext i
    simp [Finset.sum_apply,coord]
  calc
    _ = Dᵀ.cramer (∑ j, A (w s) j • coord j) s := by
      rw [← hr,Matrix.cramer_transpose_apply,he]
    _ = _ := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,hj,mul_comm]

end Rota.Field5
