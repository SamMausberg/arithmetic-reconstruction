import Arithmetic.Bases.FinalRow.RotaFieldCoordinate
import Arithmetic.Bases.FinalRow.RotaFieldFrame

/-! Multilinearity and covariance of the column determinant. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]
set_option maxRecDepth 6000

lemma box_swap (a b c d e : Vec K) :
    box a b d c e = -box a b c d e := by
  let A : Mat K := Matrix.of ![a,b,c,d,e]
  have hh : Matrix.of ![a,b,d,c,e] = A.submatrix (Equiv.swap 2 3) id := by
    ext i j
    fin_cases i <;> rfl
  refine (congrArg Matrix.det hh).trans ((Matrix.det_permute (Equiv.swap 2 3) A).trans ?_)
  rw [Equiv.Perm.sign_swap (by decide : (2:Idx) ≠ 3)]
  change _ = -A.det
  simp

lemma box_scale₁ (a b c d e : Vec K) (z : K) :
    box a (z • b) c d e = z * box a b c d e := by
  let A : Mat K := Matrix.of ![a,b,c,d,e]
  have hh (v : Vec K) : Matrix.of ![a,v,c,d,e] = A.updateRow 1 v := by
    ext i j
    fin_cases i <;> rfl
  exact (congrArg Matrix.det (hh (z • b))).trans ((Matrix.det_updateRow_smul A 1 z b).trans
    (congrArg (fun u ↦ z * u) (congrArg Matrix.det (hh b).symm)))

lemma box_scale₂ (a b c d e : Vec K) (z : K) :
    box a b (z • c) d e = z * box a b c d e := by
  let A : Mat K := Matrix.of ![a,b,c,d,e]
  have hh (v : Vec K) : Matrix.of ![a,b,v,d,e] = A.updateRow 2 v := by
    ext i j
    fin_cases i <;> rfl
  exact (congrArg Matrix.det (hh (z • c))).trans ((Matrix.det_updateRow_smul A 2 z c).trans
    (congrArg (fun u ↦ z * u) (congrArg Matrix.det (hh c).symm)))

lemma box_resolve (a b c d e : Vec K) :
    box a b c d e = ∑ j, box a b c d (coord j) * e j := by
  let A : Mat K := Matrix.of ![a,b,c,d,0]
  have hh (v : Vec K) : Aᵀ.cramer v 4 = box a b c d v := by
    have he : A.updateRow 4 v = Matrix.of ![a,b,c,d,v] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply A v 4).trans (congrArg Matrix.det he)
  have he : e = ∑ j, e j • coord j := by
    funext i
    simp [Finset.sum_apply,coord]
  calc
    _ = Aᵀ.cramer (∑ j, e j • coord j) 4 := by rw [← he,hh]
    _ = _ := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,hh,mul_comm]

lemma trial_mul (U V X Y Z : Mat K) (p q s t : Perm) (i j : Idx) :
    (trial U V X Y p q s t * Z) i j =
    box (column U (p i)) (column V (q i)) (column X (s i)) (column Y (t i)) (column Z j) := by
  rw [Matrix.mul_apply,box_resolve]
  rfl

lemma box_transform (E : Mat K) (a b c d e : Vec K) :
    box (E *ᵥ a) (E *ᵥ b) (E *ᵥ c) (E *ᵥ d) (E *ᵥ e) =
      E.det * box a b c d e := by
  let A : Mat K := Matrix.of ![a,b,c,d,e]
  have hh : Matrix.of ![E *ᵥ a,E *ᵥ b,E *ᵥ c,E *ᵥ d,E *ᵥ e] = A * Eᵀ := by
    ext i j
    have h := dotProduct_comm (E j) (A i)
    fin_cases i <;> exact h
  refine (congrArg Matrix.det hh).trans ((Matrix.det_mul A Eᵀ).trans ?_)
  change _ = E.det * A.det
  rw [Matrix.det_transpose,mul_comm]

lemma column_mul (E A : Mat K) (j : Idx) : column (E * A) j = E *ᵥ column A j := rfl

lemma trial_transform (E U V X Y : Mat K) (p q s t : Perm) :
    trial (E*U) (E*V) (E*X) (E*Y) p q s t * E =
      E.det • trial U V X Y p q s t := by
  ext i j
  rw [trial_mul,column_mul,column_mul,column_mul,column_mul]
  have he : column E j = E *ᵥ coord j := by rw [← column_one,← column_mul,Matrix.mul_one]
  rw [he,box_transform]
  rfl

end Rota.Field5
