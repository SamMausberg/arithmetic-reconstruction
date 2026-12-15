import Arithmetic.Arrangements.Orbits.OrbitLift

/-!
Orbit closure is used in its polynomial sense. Left and right
invertible factors vary independently. Over finite fields the same
argument even works for the identities of the geometric orbit.
-/
noncomputable section
namespace Orbit
open MvPolynomial
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def Closure (A B : Fin 3 → Matrix J I K) : Prop :=
  ∀ p : MvPolynomial (Axis I J) K, (∀ (L : Matrix J J K) (R : Matrix I I K),
    IsUnit L → IsUnit R → aeval (entries (fun i => L * A i * R)) p = 0) →
    aeval (entries B) p = 0

namespace Family
abbrev Var (I J : Type) := (J × J) ⊕ (I × I) ⊕ Unit
abbrev Coord (I J K : Type) [Field K] := MvPolynomial (Var I J) K

def left : Matrix J J (Coord I J K) := Matrix.of fun i j => X (.inl (i,j))
def right : Matrix I I (Coord I J K) := Matrix.of fun i j => X (.inr (.inl (i,j)))
def t : Coord I J K := X (.inr (.inr ()))

def atPoint (L : Matrix J J K) (R : Matrix I I K) (a : K) : Coord I J K →ₐ[K] K :=
  aeval (Sum.elim (fun x => L x.1 x.2) (Sum.elim (fun x => R x.1 x.2) (fun _ => a)))

variable (L : Matrix J J K) (R : Matrix I I K) (a : K)
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem at_t : atPoint L R a t = a := aeval_X _ _
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem at_left : left.map (atPoint L R a) = L := Matrix.ext fun _ _ => aeval_X _ _
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem at_right : right.map (atPoint L R a) = R := Matrix.ext fun _ _ => aeval_X _ _

theorem den_ne : den left right (t : Coord I J K) ≠ 0 := by
  let f := atPoint (1 : Matrix J J K) (1 : Matrix I I K) 1
  have hdet {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U (Coord I J K)) :
      f M.det = (M.map f).det := f.toRingHom.map_det M
  intro h
  have hh := congrArg f h
  rw [den,map_mul,map_mul,map_pow,hdet,hdet,map_zero] at hh
  simp only [f,at_left,at_right,at_t,Matrix.det_one,one_pow,mul_one] at hh
  exact one_ne_zero hh

variable (A B : Fin 3 → Matrix J I K)

omit [DecidableEq I] [DecidableEq J] in
theorem at_moved (i : Fin 3) :
    (moved A left right i).map (atPoint L R a) = L * A i * R := by
  rw [moved,map_product,map_product,at_left,at_right,map_constant]
  rfl

theorem at_letters :
    (fun x => atPoint L R 0 (letters (gauge A left right t) x)) =
      marked (fun i => L * A i * R) := by
  funext x
  rcases x with ⟨i,j,k⟩ | y
  · exact Matrix.ext_iff.mpr (at_moved L R 0 A i) j k
  rcases y with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨⟩ <;>
    simp only [letters,marked,Sum.elim_inr,Sum.elim_inl,gauge,den,Matrix.smul_apply,
      smul_eq_mul,map_mul,map_pow,at_t,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]

def dropVars (x : Labels I J) : MvPolynomial (Axis I J) K := Sum.elim X (fun _ => 0) x

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem erase (p : MvPolynomial (Labels I J) K) :
    aeval (R:=K) (entries B) (aeval (dropVars (K:=K)) p) = aeval (marked B) p := by
  rw [evaluate]
  have h : (fun x => aeval (R:=K) (entries B) (dropVars (K:=K) x)) = marked B := by
    funext x
    cases x <;> simp [dropVars,marked]
  rw [h]

theorem specialize (h : Closure A B) :
    specializes (letters (gauge A left right (t : Coord I J K))) (marked B) := by
  intro p hp
  rw [←erase]
  apply h
  intro U V _ _
  rw [erase]
  have he := congrArg (atPoint U V 0) hp
  rw [evaluate,at_letters,map_zero] at he
  exact he

end Family

theorem closure_pre {A B : Fin 3 → Matrix J I K} (h : Closure A B) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) :=
  at_zero (gauge A Family.left Family.right (Family.t : Family.Coord I J K)) Family.den_ne (Family.specialize A B h)

end Orbit
