import Arithmetic.Arrangements.Orbits.OrbitMap
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A polynomial family of comparisons. The extra parameter allows
all maps of the comparison to vanish at the marked point. -/
noncomputable section
namespace Orbit
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def moved (A : Fin 3 → Matrix J I K) (X : Matrix J J R) (Y : Matrix I I R) :=
  fun i => X * constant R A i * Y

def den (X : Matrix J J R) (Y : Matrix I I R) (t : R) :=
  t^2 * X.det * Y.det

def gauge (A : Fin 3 → Matrix J I K) (X : Matrix J J R) (Y : Matrix I I R) (t : R) :
    Comparison A (moved A X Y) (den X Y t) where
  F := t • Y.adjugate
  G := (t * X.det) • Y
  U := (t * Y.det) • X
  V := t • X.adjugate
  FG := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.adjugate_mul,smul_smul,smul_smul]
    congr 1
    unfold den
    ring
  GF := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,smul_smul]
    congr 1
    unfold den
    ring
  UV := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,smul_smul]
    congr 1
    unfold den
    ring
  VU := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.adjugate_mul,smul_smul,smul_smul]
    congr 1
    unfold den
    ring
  forward i := by
    rw [moved,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc _ Y,Matrix.mul_adjugate,
      Matrix.mul_smul,Matrix.mul_one,smul_smul]
  reverse i := by
    rw [moved,Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,smul_smul]

end Orbit
