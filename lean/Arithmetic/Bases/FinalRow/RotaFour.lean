import Arithmetic.Bases.FinalRow.RotaFourOdd
import Arithmetic.Bases.FinalRow.RotaFourBinary

/-!
# A universal rank-four prefix over every field

Three arbitrary bases have an arrangement with independent hyperplane
normals. It can be completed by any fourth basis.
-/
open Matrix
open scoped Classical

noncomputable section
namespace Rota.Field4

variable {K : Type*} [Field K] {E X Y Z : Mat K}

set_option maxRecDepth 5000

lemma box_resolve (a b c e : Vec K) :
    box a b c e = ∑ j, box a b c (coord j) * e j := by
  let A : Mat K := Matrix.of ![a,b,c,0]
  have hh (v : Vec K) : Aᵀ.cramer v 3 = box a b c v := by
    have he : A.updateRow 3 v = Matrix.of ![a,b,c,v] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply A v 3).trans (congrArg Matrix.det he)
  have he : e = ∑ j, e j • coord j := by
    funext i
    simp [Finset.sum_apply,coord]
  calc
    _ = Aᵀ.cramer (∑ j, e j • coord j) 3 := by rw [← he,hh]
    _ = _ := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,hh,mul_comm]

lemma trial_mul (U X Y Z : Mat K) (p s t : Perm) (i j : Idx) :
    (trial U X Y p s t * Z) i j =
    box (column U (p i)) (column X (s i)) (column Y (t i)) (column Z j) := by
  rw [Matrix.mul_apply,box_resolve]
  rfl

lemma box_transform (E : Mat K) (a b c e : Vec K) :
    box (E *ᵥ a) (E *ᵥ b) (E *ᵥ c) (E *ᵥ e) =
      E.det * box a b c e := by
  let A : Mat K := Matrix.of ![a,b,c,e]
  have hh : Matrix.of ![E *ᵥ a,E *ᵥ b,E *ᵥ c,E *ᵥ e] = A * Eᵀ := by
    ext i j
    have h := dotProduct_comm (E j) (A i)
    fin_cases i <;> exact h
  refine (congrArg Matrix.det hh).trans ((Matrix.det_mul A Eᵀ).trans ?_)
  change _ = E.det * A.det
  rw [Matrix.det_transpose,mul_comm]

lemma column_mul (E A : Mat K) (j : Idx) : column (E * A) j = E *ᵥ column A j := rfl

lemma trial_transform (E U X Y : Mat K) (p s t : Perm) :
    trial (E*U) (E*X) (E*Y) p s t * E =
      E.det • trial U X Y p s t := by
  ext i j
  rw [trial_mul,column_mul,column_mul,column_mul]
  have he : column E j = E *ᵥ coord j := by rw [← column_one,← column_mul,Matrix.mul_one]
  rw [he,box_transform]
  rfl

lemma transversal (M : Mat K) (h : M.det ≠ 0) : ∃ p : Perm, ∀ i, M i (p i) ≠ 0 := by
  rw [← Matrix.det_transpose,Matrix.det_apply'] at h
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h' := right_ne_zero_of_mul hp
  exact ⟨p,fun i ↦ Finset.prod_ne_zero_iff.mp h' i (Finset.mem_univ _)⟩

theorem Prefix.complete (h : Prefix E X Y) (hz : Z.det ≠ 0) : Arranged E X Y Z := by
  obtain ⟨p,s,t,h⟩ := h
  have hh : (trial E X Y p s t * Z).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero h hz
  obtain ⟨u,hu⟩ := transversal _ hh
  exact ⟨p,s,t,u,fun i ↦ by simpa only [trial_mul] using hu i⟩


theorem Prefix.transform (h : Prefix E X Y) {A : Mat K} (ha : A.det ≠ 0) :
    Prefix (A*E) (A*X) (A*Y) := by
  obtain ⟨p,s,t,h⟩ := h
  have hh := congrArg Matrix.det (trial_transform A E X Y p s t)
  have hh' := (Matrix.det_mul _ _).symm.trans (hh.trans (Matrix.det_smul _ _))
  have ht : (trial (A*E) (A*X) (A*Y) p s t).det * A.det ≠ 0 := by
    rw [hh']; exact mul_ne_zero (pow_ne_zero _ ha) h
  exact ⟨p,s,t,left_ne_zero_of_mul ht⟩

theorem canonical_prefix (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix 1 X Y := by
  by_cases h2 : (2 : K) = 0
  · exact Binary.canonical h2 hx hy
  exact Odd.canonical h2 hx hy

theorem universal_prefix (he : E.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    Prefix E X Y := by
  have hi := E.mul_nonsing_inv (isUnit_iff_ne_zero.mpr he)
  have hi' : E⁻¹.det ≠ 0 := by
    have hh := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact right_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  have hu {A : Mat K} (hA : A.det ≠ 0) : (E⁻¹ * A).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hi' hA
  have hp := (canonical_prefix (hu hx) (hu hy)).transform he
  rwa [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hi, Matrix.one_mul, Matrix.one_mul] at hp

theorem arranged (he : E.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hz : Z.det ≠ 0) :
    Arranged E X Y Z := (universal_prefix he hx hy).complete hz

end Rota.Field4
