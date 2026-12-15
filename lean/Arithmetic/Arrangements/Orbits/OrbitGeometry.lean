import Arithmetic.Arrangements.Orbits.OrbitGeneric
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
The generic-matrix definition of orbit closure agrees with polynomial
vanishing on the invertible orbit after passage to any infinite extension.
We prove coefficient descent by applying arbitrary base-linear functionals
to the coefficients. Density follows by multiplying by the denominator
and evaluating on all pairs of matrices.
-/
noncomputable section
namespace Orbit
open MvPolynomial
variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {α β : Type}

namespace Coefficients
variable (l : E →ₗ[K] K)

def project (p : MvPolynomial α E) : MvPolynomial α K :=
  Finsupp.mapRange l (map_zero l) p

theorem project_zero : project l (0 : MvPolynomial α E) = 0 := by
  ext
  simp [project]

theorem project_C (a : E) :
    project l (C a : MvPolynomial α E) = C (l a) := by
  classical
  ext m
  simp only [project,coeff_mapRange,coeff_C]
  split <;> simp

theorem project_add (p q : MvPolynomial α E) :
    project l (p + q) = project l p + project l q := by
  ext m
  simp [project,coeff_add]

theorem project_scalar (a : E) (b : K) :
    l (a * algebraMap K E b) = l a * b := by
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem project_mul (p : MvPolynomial α E) (q : MvPolynomial α K) :
    project l (p * map (algebraMap K E) q) = project l p * q := by
  classical
  ext m
  simp only [project,coeff_mapRange,coeff_mul,coeff_map,map_sum,project_scalar]

theorem project_mul_X (p : MvPolynomial α E) (x : α) :
    project l (p * X x) = project l p * X x := by
  simpa only [map_X] using project_mul l p (X x)

theorem project_eval (a : α → MvPolynomial β K) (p : MvPolynomial α E) :
    project l (aeval (map (algebraMap K E) ∘ a) p) = aeval a (project l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [project_C,aeval_C,aeval_C,algebraMap_eq,algebraMap_eq,project_C]
  | add p q hp hq => rw [map_add,project_add,hp,hq,project_add,map_add]
  | mul_X p x hp =>
    rw [map_mul,aeval_X,Function.comp_apply,project_mul,hp,project_mul_X,map_mul,aeval_X]

theorem project_value (b : α → K) (p : MvPolynomial α E) :
    l (aeval (algebraMap K E ∘ b) p) = aeval b (project l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [project_C,aeval_C,aeval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,project_add,map_add]
  | mul_X p x hp =>
    rw [map_mul,aeval_X,Function.comp_apply,project_scalar,hp,project_mul_X,map_mul,aeval_X]

theorem base_change (a : α → MvPolynomial β K) (b : α → K) :
    specializes (map (algebraMap K E) ∘ a) (algebraMap K E ∘ b) ↔ specializes a b := by
  constructor
  · intro h p hp
    have e := h (map (algebraMap K E) p) (by
      rw [aeval_map_algebraMap]
      have he := congrArg (mapAlgHom (Algebra.ofId K E) :
        MvPolynomial β K →ₐ[K] MvPolynomial β E) hp
      rw [evaluate,map_zero] at he
      exact he)
    rw [aeval_map_algebraMap] at e
    exact (aeval_algebraMap_eq_zero_iff_of_injective E (algebraMap K E).injective).mp e
  · intro h p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    rw [project_value]
    apply h
    rw [← project_eval,hp,project_zero]

end Coefficients

variable {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {A B : Fin 3 → Matrix J I K}

namespace Family

omit [DecidableEq I] [DecidableEq J] in
theorem generic_map (A : Fin 3 → Matrix J I K) :
    (map (algebraMap K E) ∘ entries (moved A (left : Matrix J J (Coord I J K)) right)) =
      entries (moved (constant E A) (left : Matrix J J (Coord I J E)) right) := by
  let f : Coord I J K →ₐ[K] Coord I J E := mapAlgHom (Algebra.ofId K E)
  have hl : left.map f = left := Matrix.ext fun _ _ => map_X _ _
  have hr : right.map f = right := Matrix.ext fun _ _ => map_X _ _
  have hc (i) : constant (Coord I J E) A i = constant (Coord I J E) (constant E A) i :=
    Matrix.ext fun _ _ => IsScalarTower.algebraMap_apply K E (Coord I J E) _
  funext ⟨i,j,k⟩
  have em : (moved A left right i).map f =
      moved (constant E A) left right i := by
    rw [moved,moved,map_product,map_product,hl,hr,map_constant,hc]
  exact Matrix.ext_iff.mpr em j k

/-- The universal denominator vanishes at singular matrices. Multiplying by it
lets us test the resulting identity at every point of an infinite field. -/
theorem dense [Infinite K] (A : Fin 3 → Matrix J I K) (p : MvPolynomial (Axis I J) K)
    (h : ∀ (L : Matrix J J K) (R : Matrix I I K), IsUnit L → IsUnit R →
      aeval (entries (fun i => L * A i * R)) p = 0) :
    aeval (entries (moved A (left : Matrix J J (Coord I J K)) right)) p = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (den_ne (K:=K) (I:=I) (J:=J))
  apply MvPolynomial.funext
  intro x
  let f : Coord I J K →ₐ[K] K := aeval x
  let L := left.map f
  let R := right.map f
  have hdet {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U (Coord I J K)) :
      f M.det = (M.map f).det := f.toRingHom.map_det M
  have e : (fun i => f (entries (moved A left right) i)) =
      entries (fun i => L * A i * R) := by
    funext ⟨i,j,k⟩
    have em : (moved A left right i).map f = L * A i * R := by
      rw [moved,map_product,map_product,map_constant]
      rfl
    exact Matrix.ext_iff.mpr em j k
  change f _ = f 0
  rw [map_zero,map_mul,evaluate,e,den,map_mul,map_mul,hdet,hdet]
  by_cases hl : L.det = 0
  · rw [show (left.map f).det = 0 from hl,mul_zero,zero_mul,zero_mul]
  by_cases hr : R.det = 0
  · rw [show (right.map f).det = 0 from hr,mul_zero,zero_mul]
  rw [h L R (L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hl))
    (R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hr)),mul_zero]

end Family

omit [DecidableEq I] [DecidableEq J] in
theorem polynomial_base_change (E : Type) [Field E] [Algebra K E] :
    PolynomialClosure (constant E A) (constant E B) ↔ PolynomialClosure A B := by
  unfold PolynomialClosure
  rw [← Family.generic_map]
  exact Coefficients.base_change _ (entries B)

theorem Closure.polynomial (h : Closure A B) : PolynomialClosure A B := by
  intro p hp
  apply h
  intro L R _ _
  have he := congrArg (Family.atPoint L R 0) hp
  rw [evaluate,map_zero] at he
  have e : (fun i => Family.atPoint L R 0
      (entries (moved A Family.left Family.right) i)) =
      entries (fun i => L * A i * R) := by
    funext ⟨i,j,k⟩
    exact Matrix.ext_iff.mpr (Family.at_moved L R 0 A i) j k
  rw [e] at he
  exact he

theorem PolynomialClosure.closure [Infinite K] (h : PolynomialClosure A B) :
    Closure A B := fun p hp => h p (Family.dense A p hp)

/-- In particular one may take E to be an algebraic closure of K. -/
theorem geometric_iff_polynomial (E : Type) [Field E] [Algebra K E] [Infinite E] :
    Closure (constant E A) (constant E B) ↔ PolynomialClosure A B := by
  rw [← polynomial_base_change E]
  exact ⟨Closure.polynomial,PolynomialClosure.closure⟩

/-- A comparison over the original field from vanishing on an extended orbit. -/
theorem geometric_descent_pre (h : Closure (constant E A) (constant E B)) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) :=
  polynomial_pre ((polynomial_base_change E).mp h.polynomial)

/-- The orbit over an algebraic closure gives precisely the base-field identities. -/
theorem algebraic_iff_polynomial :
    Closure (constant (AlgebraicClosure K) A) (constant (AlgebraicClosure K) B) ↔
      PolynomialClosure A B :=
  geometric_iff_polynomial (AlgebraicClosure K)

open Virtual RankHom

/-- The same binary triples work in all characteristics. For each common
summand over K, test vanishing on the orbit over an algebraic closure of K. -/
theorem geometric_separation :
    ∃ (n : ℕ) (M N : Support), ∀ (K : Type) [Field K],
      let A := RankHom.cast K (decode n M)
      let B := RankHom.cast K (decode n N)
      Order A B ∧ Pencils A B ∧ ¬Stable K (n,M,N) ∧
        ∀ (k : ℕ), 0 < k → ∀ (U V : Type) [Fintype U] [Fintype V]
          [DecidableEq U] [DecidableEq V] (Z : Fin 3 → Matrix V U K),
          ¬Closure (constant (AlgebraicClosure K) (plus (copies (Fin k) A) Z))
                    (constant (AlgebraicClosure K) (plus (copies (Fin k) B) Z)) := by
  obtain ⟨n,M,N,h⟩ := polynomial_separation
  refine ⟨n,M,N,fun K _ => ?_⟩
  obtain ⟨ho,hp,hv,hg⟩ := h K
  refine ⟨ho,hp,hv,?_⟩
  intro k hk U V _ _ _ _ Z hZ
  exact hg ⟨k,hk,U,V,inferInstance,inferInstance,inferInstance,inferInstance,Z,
    algebraic_iff_polynomial.mp hZ⟩

end Orbit
