import Arithmetic.Arrangements.Orbits.OrbitTheorem

/-!
Polynomial orbit closure over arbitrary fields.

A polynomial identity for two independent generic matrices is stronger
than vanishing on each rational change of basis over a finite field.
Here the identities are tested before any specialization of the matrices.
The extra variable `t` in the ambient polynomial ring does not occur in
the two generic matrices. Setting only `t` to zero kills the gauge maps
while preserving the entire generic family of triples.
-/
noncomputable section
namespace Orbit
open MvPolynomial
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Every identity of the generic two-sided translate of A holds at B. -/
def PolynomialClosure (A B : Fin 3 → Matrix J I K) : Prop :=
  specializes (entries (moved A (Family.left : Matrix J J (Family.Coord I J K))
    Family.right)) (entries B)

namespace Family

/-- Set the auxiliary parameter to zero, keeping both generic matrices. -/
def zeroParam : Coord I J K →ₐ[K] Coord I J K :=
  aeval (Sum.elim (fun x => X (.inl x))
    (Sum.elim (fun x => X (.inr (.inl x))) (fun _ => 0)))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem zeroParam_left :
    left.map (zeroParam : Coord I J K →ₐ[K] Coord I J K) = left :=
  Matrix.ext fun _ _ => aeval_X _ _

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem zeroParam_right :
    right.map (zeroParam : Coord I J K →ₐ[K] Coord I J K) = right :=
  Matrix.ext fun _ _ => aeval_X _ _

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem zeroParam_t : zeroParam (t : Coord I J K) = 0 := aeval_X _ _

variable (A B : Fin 3 → Matrix J I K)

omit [DecidableEq I] [DecidableEq J] in
theorem zeroParam_moved (i : Fin 3) :
    (moved A left right i).map (zeroParam : Coord I J K →ₐ[K] Coord I J K) =
      moved A left right i := by
  rw [moved,map_product,map_product,zeroParam_left,zeroParam_right,map_constant]

theorem zeroParam_letters :
    (fun x => zeroParam (letters (gauge A left right (t : Coord I J K)) x)) =
      (fun x => aeval (entries (moved A (left : Matrix J J (Coord I J K)) right))
        (dropVars (K:=K) x)) := by
  funext x
  rcases x with ⟨i,j,k⟩ | y
  · rw [dropVars,Sum.elim_inl,aeval_X]
    exact Matrix.ext_iff.mpr (zeroParam_moved A i) j k
  rcases y with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨⟩ <;>
    simp only [letters,dropVars,Sum.elim_inr,Sum.elim_inl,gauge,den,Matrix.smul_apply,
      smul_eq_mul,map_mul,map_pow,zeroParam_t,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,map_zero]

theorem specialize_polynomial (h : PolynomialClosure A B) :
    specializes (letters (gauge A left right (t : Coord I J K))) (marked B) := by
  intro p hp
  rw [←erase]
  apply h
  have e := congrArg (zeroParam : Coord I J K →ₐ[K] Coord I J K) hp
  rw [evaluate,zeroParam_letters,map_zero] at e
  rw [evaluate]
  exact e

end Family

/-- The closure-to-comparison implication over the original field. -/
theorem polynomial_pre {A B : Fin 3 → Matrix J I K} (h : PolynomialClosure A B) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) :=
  at_zero (gauge A Family.left Family.right (Family.t : Family.Coord I J K))
    Family.den_ne (Family.specialize_polynomial A B h)

open Virtual RankHom

def PolynomialGeometric (A B : Fin 3 → Matrix J I K) : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (_ : DecidableEq U) (_ : DecidableEq V) (Z : Fin 3 → Matrix V U K),
    PolynomialClosure (plus (copies (Fin k) A) Z) (plus (copies (Fin k) B) Z)

theorem polynomial_geometric_pre {A B : Fin 3 → Matrix J I K}
    (g : PolynomialGeometric A B) :
    ∃ n : ℕ, 0 < n ∧ Pre (n • cl (matrixRep A)) (n • cl (matrixRep B)) := by
  obtain ⟨k,hk,U,V,_,_,_,_,Z,h⟩ := g
  obtain ⟨r,hr,hp⟩ := polynomial_pre h
  rw [cl_plus,cl_plus,cl_copies,cl_copies,smul_add,smul_add,smul_smul,smul_smul] at hp
  exact ⟨r*k,Nat.mul_pos hr hk,hp.cancel⟩

theorem polynomial_stable {s : Code}
    (g : PolynomialGeometric (coeff K s.1 s.2.1) (coeff K s.1 s.2.2)) :
    Stable K s := by
  obtain ⟨r,hr,h⟩ := polynomial_geometric_pre g
  exact realize hr h

theorem polynomial_separation :
    ∃ (n : ℕ) (M N : Support), ∀ (K : Type) [Field K],
      let A := RankHom.cast K (decode n M)
      let B := RankHom.cast K (decode n N)
      Order A B ∧ Pencils A B ∧ ¬Stable K (n,M,N) ∧ ¬PolynomialGeometric A B := by
  obtain ⟨n,M,N,h⟩ := separation
  refine ⟨n,M,N,fun K _ => ?_⟩
  obtain ⟨ho,hp,hv,_⟩ := h K
  exact ⟨ho,hp,hv,fun g => hv (polynomial_stable
    (by rw [coeff_cast,coeff_cast]; exact g))⟩

end Orbit
