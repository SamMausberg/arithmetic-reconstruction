import Arithmetic.Bases.Binary.RotaBinCover
import Arithmetic.Bases.FinalRow.RotaFieldBridge

/-! Reduction of arbitrary binary inputs to the 885 representatives. -/

open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5.Binary

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private lemma inv_mul_ne {A B : Mat K} (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    (A⁻¹ * B).det ≠ 0 := by
  have h := A.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr ha)
  rw [Matrix.det_mul]
  exact mul_ne_zero (left_ne_zero_of_mul (h.symm ▸ one_ne_zero)) hb

private lemma permuted {E Z X Y : Mat K} (p q : Perm)
    (h : Prefix (E.submatrix id p) (Z.submatrix id q) X Y) : Prefix E Z X Y := by
  obtain ⟨a,b,s,t,h⟩ := h
  exact ⟨a.trans p,b.trans q,s,t,h⟩

theorem reduce
    (h : ∀ z ∈ reps, ∀ X Y : Mat K, X.det ≠ 0 → Y.det ≠ 0 → Prefix 1 (decode z) X Y)
    {E Z X Y : Mat K} (he : E.det ≠ 0) (hz : Z.det ≠ 0)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix E Z X Y := by
  obtain ⟨z,hz',p,hp⟩ := Orbit.cover (inv_mul_ne he hz)
  let U := E.submatrix id p.1.symm
  have hu : U.det ≠ 0 := Orbit.relabel_ne he (Equiv.refl _,p.1.symm)
  have h₁ : (E⁻¹ * Z).submatrix id p.2.symm = (decode z).submatrix p.1 id := by
    rw [← hp]
    ext i j
    simp [Orbit.relabel]
  have h₂ : U * decode z = Z.submatrix id p.2.symm := by
    calc
      U * decode z = E * ((decode z).submatrix p.1 id) :=
        Matrix.submatrix_id_mul_right E (decode z) id p.1.symm
      _ = E * ((E⁻¹ * Z).submatrix id p.2.symm) := by rw [h₁]
      _ = (E * (E⁻¹ * Z)).submatrix id p.2.symm :=
        (Matrix.submatrix_mul E _ id id _ Function.bijective_id).symm
      _ = _ := by rw [← Matrix.mul_assoc,E.mul_nonsing_inv (isUnit_iff_ne_zero.mpr he),
        Matrix.one_mul]
  have h₃ := (h z hz' _ _ (inv_mul_ne hu hx) (inv_mul_ne hu hy)).transform hu
  rw [Matrix.mul_one,h₂,← Matrix.mul_assoc U U⁻¹,← Matrix.mul_assoc U U⁻¹,
    U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hu),Matrix.one_mul,Matrix.one_mul] at h₃
  exact permuted p.1.symm p.2.symm h₃

end Rota.Field5.Binary
