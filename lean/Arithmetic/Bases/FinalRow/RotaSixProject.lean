import Arithmetic.Bases.FinalRow.RotaSixLists

/-!
# Holding one label fixed in the second exceptional basis

For a fixed permutation slot, alternating over the remaining labels
gives a determinant with one row of the corresponding projector.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Six

variable {K : Type*} [Field K]

structure Frame (K : Type*) [Field K] where
  x : I → Vec K
  u : I → Vec K
  dual (a b : I) : u a ⬝ᵥ x b = if a = b then 1 else 0
  complete (i j : I) : (∑ a, x a i * u a j) = if i = j then 1 else 0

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

def proj (a : I) : Mat K := Matrix.of (fun i j ↦ X.x a i * X.u a j)

def profile (a : I) : Vec K := fun i ↦ X.x a i * X.u a i

theorem trace (a : I) : ∑ i, X.profile a i = 1 := by
  change X.x a ⬝ᵥ X.u a = 1
  rw [dotProduct_comm, X.dual, if_pos rfl]

theorem profile_sum (i : I) : ∑ a, X.profile a i = 1 := by
  simpa [profile] using X.complete i i

theorem dot_self (a : I) : X.u a ⬝ᵥ X.x a = 1 := by
  rw [X.dual, if_pos rfl]

theorem dot_other {a b : I} (h : a ≠ b) : X.u a ⬝ᵥ X.x b = 0 := by
  rw [X.dual, if_neg h]

end Frame

def alt (X : Mat K) (s a : I) (w : I → I) : K :=
  ∑ p : Perm, if p s = a then ((Equiv.Perm.sign p : ℤ) : K) * ∏ i, X (w i) (p i) else 0

def rowProj (A : Mat K) (s : I) (w : I → I) : Mat K :=
  Matrix.of (fun i j ↦ if i = s then A (w i) j else (coord (w i) : Vec K) j)

theorem rowProj_det (A : Mat K) (s : I) (w : I → I) :
    (rowProj A s w).det =
      ∑ j, (wordSign (Function.update w s j) : K) * A (w s) j := by
  let D : Mat K := Matrix.of (fun i ↦ coord (w i))
  have he : rowProj A s w = D.updateRow s (A (w s)) := by
    ext i j
    by_cases hi : i = s <;> simp [hi,rowProj,D,Matrix.updateRow_apply]
  have hj (j : I) : Dᵀ.cramer (coord j) s = (wordSign (Function.update w s j) : K) := by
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


variable {α : Type*}
def altSum (s a : I) (f : Perm → K) : K :=
  ∑ p : Perm, if p s = a then ((Equiv.Perm.sign p : ℤ) : K) * f p else 0

theorem alt_zero (s a : I) : altSum s a (fun _ ↦ (0 : K)) = 0 := by simp [altSum]

theorem alt_add (s a : I) (f g : Perm → K) :
    altSum s a (fun u ↦ f u + g u) = altSum s a f + altSum s a g := by
  rw [altSum, altSum, altSum, ← sum_add_distrib]
  exact sum_congr rfl (fun u _ ↦ by split <;> simp [mul_add])

theorem alt_mul_left (s a : I) (k : K) (f : Perm → K) :
    altSum s a (fun u ↦ k * f u) = k * altSum s a f := by
  rw [altSum, altSum, mul_sum]
  apply sum_congr rfl
  intro u _
  split <;> ring


theorem altSum_sumL (s a : I) (l : List α) (f : α → Perm → K) :
    altSum s a (fun u ↦ sumL l (fun x ↦ f x u)) =
      sumL l (fun x ↦ altSum s a (f x)) := by
  induction l with
  | nil => simp only [sumL_nil, alt_zero]
  | cons x l ih =>
    simp only [sumL_cons, alt_add] at ih ⊢
    rw [ih]

theorem sumL_switch (l : List α) (f : α → Perm → K) :
    (∑ u, sumL l (fun x ↦ f x u)) = sumL l (fun x ↦ ∑ u, f x u) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [sumL_cons, sum_add_distrib, ih]

theorem Frame.conjugate (F : Frame K) (e : Perm) (a b : I) :
    (∑ i, F.x a (e i) * F.u b (e i)) = if a = b then 1 else 0 := by
  rw [Equiv.sum_comp e (fun i ↦ F.x a i * F.u b i)]
  change F.x a ⬝ᵥ F.u b = _
  rw [dotProduct_comm,F.dual]
  simp only [eq_comm (a := b)]

def Frame.reindex (F : Frame K) (e : Perm) : Frame K where
  x := fun a i => F.x a (e i)
  u := fun a i => F.u a (e i)
  dual a b := by
    rw [dotProduct_comm]
    simpa only [eq_comm (a := a)] using F.conjugate e b a
  complete i j := by
    simp only [F.complete, e.injective.eq_iff]

theorem alt_eq_frame (X : Mat K) (F : Frame K) (h : F.x = column X)
    (s a : I) (w : Word) :
    alt X s a w = (rowProj (F.proj a) s w).det * X.det := by
  have entry (i j : I) : (rowProj (F.proj a) s w * X) i j =
      if i = s ∧ j ≠ a then 0 else X (w i) j := by
    rw [Matrix.mul_apply]
    by_cases hi : i = s
    · have he : ∑ k, F.u a k * X k j = if a = j then 1 else 0 := by
        have hg := F.dual a j
        rw [h] at hg
        exact hg
      simp only [rowProj,Matrix.of_apply,if_pos hi,Frame.proj,mul_assoc,← Finset.mul_sum,he]
      by_cases hj : a = j
      · subst j
        simp [h,column]
      simp [hi,hj,Ne.symm hj]
    simp [rowProj,coord,hi]
  rw [← Matrix.det_mul,← Matrix.det_transpose,Matrix.det_apply',alt]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  simp only [Matrix.transpose_apply,entry]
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

end Rota.Six
