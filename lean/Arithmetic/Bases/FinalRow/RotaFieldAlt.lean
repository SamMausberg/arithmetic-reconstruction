import Arithmetic.Bases.FinalRow.RotaFieldFrame

/-! Alternating over all but one position of a basis produces a
    determinant with one row of a rank-one projector. -/
open Matrix Function
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

def alt (X : Mat K) (s a : Idx) (w : Idx → Idx) : K :=
  ∑ p : Perm, if p s = a then ((Equiv.Perm.sign p : ℤ) : K) * ∏ i, X (w i) (p i) else 0

def rowProj (A : Mat K) (s : Idx) (w : Idx → Idx) : Mat K :=
  Matrix.of (fun i j ↦ if i = s then A (w i) j else (coord (w i) : Vec K) j)

lemma proj_mul (X : Mat K) (hx : X.det ≠ 0) (s a : Idx) (w : Idx → Idx) (i j : Idx) :
    (rowProj ((Frame.ofMatrix X hx).proj a) s w * X) i j =
      if i = s ∧ j ≠ a then 0 else X (w i) j := by
  rw [Matrix.mul_apply]
  by_cases hi : i = s
  · let F := Frame.ofMatrix X hx
    have he : ∑ k, F.u a k * X k j = if a = j then 1 else 0 := F.dual a j
    change ∑ k, rowProj (F.proj a) s w i k * X k j = _
    simp only [rowProj,Matrix.of_apply,if_pos hi,Frame.proj,mul_assoc,← Finset.mul_sum,he]
    by_cases hj : a = j
    · subst j; simp [F,Frame.ofMatrix,column]
    · simp [hi,hj,Ne.symm hj]
  simp [rowProj,coord,hi]

theorem alt_eq (X : Mat K) (hx : X.det ≠ 0) (s a : Idx) (w : Idx → Idx) :
    alt X s a w = (rowProj ((Frame.ofMatrix X hx).proj a) s w).det * X.det := by
  rw [← Matrix.det_mul,← Matrix.det_transpose,Matrix.det_apply',alt]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  simp only [Matrix.transpose_apply,proj_mul]
  by_cases hp : p s = a
  · rw [if_pos hp]
    congr 1
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    have hh : ¬ (i = s ∧ p i ≠ a) := fun h ↦ h.2 ((congrArg p h.1).trans hp)
    rw [if_neg hh]
  rw [if_neg hp]
  symm
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ s) (if_pos ⟨rfl,hp⟩)

lemma rowProj_perm (A : Mat K) (s : Idx) (w : Idx → Idx) (r : Perm) :
    rowProj A s (r ∘ w) =
      (rowProj (A.submatrix r r) s w).submatrix id r.symm := by
  ext i j
  simp only [rowProj,Matrix.of_apply,Matrix.submatrix_apply,id_eq,Function.comp_apply,
    Equiv.apply_symm_apply,coord,Equiv.symm_apply_eq]

theorem alt_perm (X : Mat K) (hx : X.det ≠ 0) (s a : Idx) (w : Idx → Idx) (r : Perm) :
    alt X s a (r ∘ w) =
      (rowProj (((Frame.ofMatrix X hx).proj a).submatrix r r) s w).det *
        ((Equiv.Perm.sign r : ℤ) : K) * X.det := by
  rw [alt_eq X hx,rowProj_perm,Matrix.det_permute',Equiv.Perm.sign_symm]
  exact congrArg (fun z ↦ z * X.det) (mul_comm _ _)

end Rota.Field5
