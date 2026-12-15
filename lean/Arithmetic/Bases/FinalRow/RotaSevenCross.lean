import Arithmetic.Bases.FinalRow.RotaSevenOrder
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases

/-! Invariance of the three-dimensional test. Each row of A or B
is one projected label. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

abbrev Mat (K : Type*) := Matrix Tri Tri K
abbrev Vec (K : Type*) := Tri → K
abbrev Perm := Equiv.Perm Tri
variable {A B C : Mat K} {p q : Perm} {i j k : Tri}

def normals (A B : Mat K) (p q : Perm) : Mat K :=
  Matrix.of (fun l => crossProduct (A (p l)) (B (q l)))

def Bad (A B : Mat K) : Prop := ∀ p q : Perm, (normals A B p q).det = 0

lemma Bad.swap (h : Bad A B) : Bad B A := by
  intro q p
  have he : normals B A q p = -normals A B p q := by
    ext i j
    exact congrFun (cross_anticomm (A (p i)) (B (q i))).symm j
  rw [he,det_neg,h p q,mul_zero]

lemma det_cross (z x y : Vec K) :
    crossProduct x y ⬝ᵥ z = (Matrix.of ![z,x,y]).det := by
  rw [dotProduct_comm]
  exact triple_product_eq_det z x y

lemma normals_covariant (A B C : Mat K) (p q : Perm) :
    normals (A*C) (B*C) p q * Cᵀ = C.det • normals A B p q := by
  ext i j
  let e : Mat K := 1
  have he : e j ⬝ᵥ normals A B p q i = normals A B p q i j := by
    change (e.mulVec _) j = _
    rw [show e = 1 from rfl,one_mulVec]
  have hm : Matrix.of ![C j,(A*C) (p i),(B*C) (q i)] =
      Matrix.of ![e j,A (p i),B (q i)] * C := by
    ext a b
    fin_cases a
    · exact congrArg (fun M : Mat K => M j b) (Matrix.one_mul C).symm
    · rfl
    rfl
  change crossProduct ((A*C) (p i)) ((B*C) (q i)) ⬝ᵥ C j =
    C.det * normals A B p q i j
  rw [det_cross,hm,det_mul,← det_cross,dotProduct_comm,mul_comm]
  exact congrArg (fun x => C.det * x) he

lemma Bad.transform (h : Bad A B) (hc : C.det ≠ 0) : Bad (A*C) (B*C) := by
  intro p q
  have hh := congrArg Matrix.det (normals_covariant A B C p q)
  rw [Matrix.det_mul,det_transpose,det_smul,h,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hc

lemma inv_det {N : Type*} [Fintype N] [DecidableEq N] {X : Matrix N N K} (h : X.det ≠ 0) :
    (X⁻¹).det ≠ 0 := by
  have he := congrArg Matrix.det (X.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h))
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

lemma Bad.axes (h : Bad A B) (hb : B.det ≠ 0) : Bad (A * B⁻¹) 1 := by
  have h' := h.transform (inv_det hb)
  rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)] at h'

lemma Bad.perm (h : Bad A B) (e : Perm) : Bad (A.submatrix e id) B := by
  intro p q
  exact h (p.trans e) q

lemma det_rows {N : Type*} [Fintype N] [DecidableEq N] {X : Matrix N N K} (h : X.det ≠ 0)
    (e : Equiv.Perm N) : (X.submatrix e id).det ≠ 0 := by
  have he := Block.perm_det Xᵀ e (by rwa [Matrix.det_transpose])
  rw [← Matrix.det_transpose]
  exact he

end Rota.Seven
