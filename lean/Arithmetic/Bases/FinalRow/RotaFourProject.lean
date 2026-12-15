import Arithmetic.Bases.FinalRow.RotaFourExpand

/-!
# Holding one label fixed in each exceptional basis

For a fixed permutation slot, alternating over the remaining labels
gives a determinant with one row of the corresponding projector.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4

variable {K : Type*} [Field K]

structure Frame (K : Type*) [Field K] where
  x : Idx → Vec K
  u : Idx → Vec K
  dual (a b : Idx) : u a ⬝ᵥ x b = if a = b then 1 else 0
  complete (i j : Idx) : (∑ a, x a i * u a j) = if i = j then 1 else 0

namespace Frame

def ofMatrix (X : Mat K) (hx : X.det ≠ 0) : Frame K where
  x := column X
  u := fun a ↦ X⁻¹ a
  dual a b := by
    have h := congrFun (congrFun (X.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hx)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  complete i j := by
    have h := congrFun (congrFun (X.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hx)) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h

variable (X : Frame K)

def proj (a : Idx) : Mat K := Matrix.of (fun i j ↦ X.x a i * X.u a j)

def profile (a : Idx) : Vec K := fun i ↦ X.x a i * X.u a i

theorem trace (a : Idx) : ∑ i, X.profile a i = 1 := by
  change X.x a ⬝ᵥ X.u a = 1
  rw [dotProduct_comm, X.dual, if_pos rfl]

theorem profile_sum (i : Idx) : ∑ a, X.profile a i = 1 := by
  simpa [profile] using X.complete i i

theorem dot_self (a : Idx) : X.u a ⬝ᵥ X.x a = 1 := by
  rw [X.dual, if_pos rfl]

theorem dot_other {a b : Idx} (h : a ≠ b) : X.u a ⬝ᵥ X.x b = 0 := by
  rw [X.dual, if_neg h]

end Frame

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

end Rota.Field4
