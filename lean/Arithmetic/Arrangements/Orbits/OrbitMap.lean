import Arithmetic.Arrangements.Orbits.OrbitSpecialization
import Arithmetic.Arrangements.Orbits.OrbitChart

/-! Change of scalars for common-denominator comparisons. -/
noncomputable section
namespace Orbit
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Fin 3 → Matrix J I K} {P : Fin 3 → Matrix J I R} {h : R}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem map_constant (f : R →ₐ[K] S) (A : Fin 3 → Matrix J I K) (i) :
    (constant R A i).map f = constant S A i := by
  ext j k
  exact f.commutes _

section
variable {U V W : Type}

@[simp] theorem map_product (f : R →ₐ[K] S) [Fintype V]
    (a : Matrix U V R) (b : Matrix V W R) :
    (a*b).map f = a.map f * b.map f := Matrix.map_mul (f := f.toRingHom)

@[simp] theorem map_scale (f : R →ₐ[K] S) (c : R) (a : Matrix U U R) :
    (c • a).map f = f c • a.map f := Matrix.map_smul' f c a (map_mul f)

@[simp] theorem map_id (f : R →ₐ[K] S) [DecidableEq U] :
    (1 : Matrix U U R).map f = 1 := Matrix.map_one f (map_zero _) (map_one _)

end

def Comparison.change (C : Comparison A P h) (f : R →ₐ[K] S) :
    Comparison A (fun i => (P i).map f) (f h) where
  F := C.F.map f
  G := C.G.map f
  U := C.U.map f
  V := C.V.map f
  FG := by rw [←map_product,C.FG,map_scale,map_id]
  GF := by rw [←map_product,C.GF,map_scale,map_id]
  UV := by rw [←map_product,C.UV,map_scale,map_id]
  VU := by rw [←map_product,C.VU,map_scale,map_id]
  forward i := by rw [← map_constant f A i,← map_product,C.forward, map_product]
  reverse i := by rw [← map_product,C.reverse,map_product,map_constant]

theorem by_domain (B : Fin 3 → Matrix J I K)
    [IsDomain R] [IsNoetherianRing R] [Algebra.FiniteType K R]
    (φ : R →ₐ[K] K) (hn : h ≠ 0) (hz : φ h = 0)
    (C : Comparison A P h) (he : ∀ i j k, φ (P i j k) = B i j k) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) := by
  obtain ⟨X⟩ := Slice.slice φ _ hn hz
  have D := C.change X.point
  rw [X.eq] at D
  refine special X.jet D B X.m X.nil ?_
  intro i j k
  have h0 : φ (P i j k - algebraMap K R (B i j k)) = 0 := by
    rw [map_sub,φ.commutes,he]
    exact sub_self _
  have hh := X.res _ h0
  rw [map_sub,X.point.commutes] at hh
  exact hh

end Orbit
