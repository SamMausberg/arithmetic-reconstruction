import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace Symmetry

/-- For the commutant of the permutation triples, j is the all-ones
matrix. The coefficient of j in this expression survives modulo nine. -/
theorem trace_cube {R : Type*} [CommRing R] (s t j : R)
    (hj : j*j = 3*j) (hn : (9:R) = 0) :
    (s+t*j)^3 = s^3 + 3*s^2*t*j := by
  have h2 : j^2 = 3*j := by rw [pow_two, hj]
  have h3 : j^3 = 0 := by
    calc
      j^3 = (j*j)*j := by ring
      _ = 3*(j*j) := by exact (congrArg (fun z => z*j) hj).trans (mul_assoc 3 j j)
      _ = 9*j := by rw [hj]; ring
      _ = 0 := by rw [hn, zero_mul]
  calc
    _ = s^3 + 3*s^2*t*j + 3*s*t^2*j^2 + t^3*j^3 := by ring
    _ = s^3 + 3*s^2*t*j + 9*s*t^2*j := by rw [h3, h2]; ring
    _ = _ := by rw [hn]; ring

/-- The off-diagonal and diagonal entries of the cubic identity
for the two-by-two matrix in the proof, with a unit off diagonal. -/
theorem trace_identity {R : Type*} [CommRing R] (s a v w x : R)
    (inv : v*w = 1) (off : (s^2-a)*v = 0)
    (diag : (s^2-a)*x = 1+s*a) :
    s^3 = -1 := by
  have hz : s^2-a = 0 := by
    calc
      _ = (s^2-a)*(v*w) := by rw [inv, mul_one]
      _ = 0 := by rw [← mul_assoc, off, zero_mul]
  rw [hz, zero_mul] at diag
  have ha := sub_eq_zero.mp hz
  calc
    _ = (1+s*a)-1 := by rw [← ha]; ring
    _ = _ := by rw [← diag]; ring

/-- Coefficients lie in A, whereas j lies in the larger algebra D.
Independence means that the j-coordinate of the zero element is zero. -/
theorem impossible {A D : Type*} [CommRing A] [CommRing D]
    (ι : A →+* D) (s t : A) (j : D)
    (hj : j*j = 3*j) (hn : (9:A) = 0) (ht : (3:A) ≠ 0)
    (hsu : IsUnit s) (htu : IsUnit t)
    (indep : ∀ a b : A, ι a + ι b*j = 0 → b = 0) :
    (ι s+ι t*j)^3 ≠ -1 := by
  intro h
  have h9 : (9 : D) = 0 := by simpa only [map_ofNat, map_zero] using congrArg ι hn
  rw [trace_cube (ι s) (ι t) j hj h9] at h
  have hz : 3*s^2*t = 0 := by
    apply indep (s^3+1)
    simp only [map_add, map_pow, map_one, map_mul, map_ofNat]
    rw [add_right_comm, h, neg_add_cancel]
  apply ht
  apply IsUnit.mul_right_cancel (hsu.pow 2)
  apply IsUnit.mul_right_cancel htu
  rw [hz, zero_mul, zero_mul]

/-- The obstruction for an actual two by two matrix, starting with a
unit off-diagonal entry and the two scalar coordinates of its trace. -/
theorem no_order_three {A D : Type*} [CommRing A] [CommRing D]
    (ι : A →+* D) (s t : A) (j : D)
    (hj : j*j = 3*j) (hn : (9:A) = 0) (ht : (3:A) ≠ 0)
    (hsu : IsUnit s) (htu : IsUnit t)
    (indep : ∀ a b : A, ι a + ι b*j = 0 → b = 0)
    (U : Matrix (Fin 2) (Fin 2) D) (hu : IsUnit (U 0 1))
    (tr : U 0 0 + U 1 1 = ι s + ι t*j) : U^3 ≠ 1 := by
  intro cub
  have off := congrArg (fun M : Matrix (Fin 2) (Fin 2) D => M 0 1) cub
  have diag := congrArg (fun M : Matrix (Fin 2) (Fin 2) D => M 0 0) cub
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply, if_true, if_neg (by decide : (0:Fin 2) ≠ 1)] at off diag
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  apply impossible ι s t j hj hn ht hsu htu indep
  rw [← tr]
  let a := U 0 0 * U 1 1 - U 0 1 * U 1 0
  apply trace_identity _ a _ _ (U 0 0) hw
  · rw [← off]
    dsimp [a]
    ring
  · rw [← diag]
    dsimp [a]
    ring

open TrivSqZeroExt
open DualNumber

/-- With j = 6 + ε the dual numbers over ℤ/9 realize the coefficient
algebra. The second component reads off the j-coordinate. -/
def j₉ : DualNumber (ZMod 9) := 6 + ε

theorem coefficient_model :
    j₉*j₉ = 3*j₉ ∧
    ∀ a b : ZMod 9, inlHom _ _ a + inlHom _ _ b * j₉ = 0 → b = 0 := by
  constructor
  · apply TrivSqZeroExt.ext <;> decide
  · intro a b h
    have hz := congrArg TrivSqZeroExt.snd h
    change snd (inl a + inl b * j₉) = 0 at hz
    rw [snd_add, DualNumber.snd_mul, snd_inl, fst_inl, snd_inl] at hz
    have he : snd j₉ = 1 := by decide
    simpa [he] using hz

/-- A concrete invertible matrix with the prescribed trace whose cube
is the identity modulo 3 but differs from it modulo 9. -/
theorem example_matrix :
    ∃ U : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 9)),
      IsUnit U ∧ IsUnit (U 0 1) ∧ U 0 0 + U 1 1 = inl (2 : ZMod 9) + j₉ ∧
      U^3 = !![1-3*ε,0;0,1-3*ε] ∧ U^3 ≠ 1 := by
  let s := inl (2 : ZMod 9) + j₉
  let U : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 9)) := !![0, 1; -s^2, s]
  let V : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 9)) := !![1-3*ε,0;0,1-3*ε]
  have cub : U^3 = V := by
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [U, V, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> apply TrivSqZeroExt.ext <;> decide
  have ord : U^9 = 1 := by
    change U^(3*3) = 1
    rw [pow_mul, cub]
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [V, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply TrivSqZeroExt.ext <;> decide
  have invertible : IsUnit U := by
    refine ⟨⟨U,U^8,?_,?_⟩,rfl⟩
    · rwa [← pow_succ']
    · rwa [← pow_succ]
  have hu : IsUnit (U 0 1) := by simp [U, s]
  have ht : U 0 0 + U 1 1 = inl (2 : ZMod 9) + j₉ := by simp [U, s]
  refine ⟨U,invertible,hu,ht,cub,?_⟩
  apply no_order_three (inlHom (ZMod 9) (ZMod 9)) 2 1 j₉ coefficient_model.1
    (by decide) (by decide) (isUnit_of_mul_eq_one 2 5 (by decide)) isUnit_one
    coefficient_model.2 U hu
  rw [map_one, one_mul]
  exact ht

end Symmetry
