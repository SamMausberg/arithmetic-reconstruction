import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
This file checks two algebraic steps of the proof. It does not formalize the
graph-to-operators argument or the upper-bound construction.
Tested with Lean v4.24.0 and mathlib v4.24.0.
-/

namespace RankGap

variable {R : Type*} [Ring R]

/-- Comparing the two expressions for the bottom-right cell. -/
theorem square_parity (u p v q : R) (hu : u * u = 1) (hq : q * q = 1)
    (h : (u*p)*(v*q) = -((u*v)*(p*q))) : p*v = -(v*p) := by
  calc
    p*v = (u*u)*(p*v)*(q*q) := by rw [hu, hq, one_mul, mul_one]
    _ = u*((u*p)*(v*q))*q := by simp only [mul_assoc]
    _ = u*(-((u*v)*(p*q)))*q := by rw [h]
    _ = -((u*u)*(v*p)*(q*q)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(v*p) := by rw [hu, hq, one_mul, mul_one]

/-- Centralizer equality by finite-dimensionality.  The algebra may be
noncommutative and the element a may be singular. -/
theorem commutes_of_commutes_square (K : Type*) [Field K] [Algebra K R]
    [FiniteDimensional K R] (a c t s : R)
    (ht : t * a = (a*a) * t) (hst : s * t = 1) (hts : t * s = 1)
    (hc : c * (a*a) = (a*a) * c) : c * a = a * c := by
  let L : Submodule K R := {
    carrier := {x | x * a = a * x}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change x*a=a*x at hx
      change y*a=a*y at hy
      change (x+y)*a=a*(x+y)
      rw [add_mul, mul_add, hx, hy]
    smul_mem' := by
      intro z x hx
      change x*a=a*x at hx
      change (z • x)*a=a*(z • x)
      rw [smul_mul_assoc, mul_smul_comm, hx] }
  have hs : s*(a*a) = a*s := by
    calc
      s*(a*a) = s*((a*a)*t)*s := by simp only [mul_assoc, hts, mul_one]
      _ = s*(t*a)*s := by rw [ht]
      _ = a*s := by rw [← mul_assoc s, hst, one_mul]
  have maps (x : R) (h : x*(a*a)=(a*a)*x) : s*x*t ∈ L := by
    change s*x*t*a = a*(s*x*t)
    calc
      s*x*t*a = s*(x*((a*a)*t)) := by simp only [mul_assoc, ht]
      _ = s*((a*a)*x)*t := by rw [← mul_assoc x, h]; simp only [mul_assoc]
      _ = a*(s*x*t) := by rw [← mul_assoc s, hs]; simp only [mul_assoc]
  have inj : Function.Injective (fun x : R => s*x*t) := by
    intro x y hxy
    have h := congrArg (fun z : R => t*z*s) hxy
    change t*(s*x*t)*s = t*(s*y*t)*s at h
    simpa only [← mul_assoc, hts, one_mul, mul_assoc (x) t s, mul_assoc (y) t s, mul_one] using h
  let F : L →ₗ[K] L := {
    toFun := fun x => ⟨s*x.val*t, maps x.val (by
      have hx : x.val*a=a*x.val := x.property
      rw [← mul_assoc, hx, mul_assoc, hx, ← mul_assoc])⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change s*(x.val+y.val)*t=s*x.val*t+s*y.val*t
      rw [mul_add, add_mul]
    map_smul' := by
      intro z x
      apply Subtype.ext
      change s*(z • x.val)*t=z • (s*x.val*t)
      rw [mul_smul_comm, smul_mul_assoc] }
  have injF : Function.Injective F := by
    intro x y hxy
    exact Subtype.ext (inj (congrArg Subtype.val hxy))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective injF ⟨s*c*t, maps c hc⟩
  have eq : x.val = c := inj (congrArg Subtype.val hx)
  rw [← eq]
  exact x.property

theorem no_finite_solution (K : Type*) [Field K] [Algebra K R]
    [FiniteDimensional K R] (a c t s : R)
    (ht : t * a = (a*a) * t) (hst : s * t = 1) (hts : t * s = 1)
    (hneg : c*a = -(a*c)) (hunit : IsUnit (a*c)) (hodd : (2:R) ≠ 0) : False := by
  have hc : c*(a*a)=(a*a)*c := by
    rw [← mul_assoc, hneg, neg_mul, mul_assoc, hneg, mul_neg, neg_neg, mul_assoc]
  have hca := commutes_of_commutes_square K a c t s ht hst hts hc
  have hzero : (2:R)*(a*c)=0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp (hca.symm.trans hneg)
  exact hodd (hunit.mul_right_cancel (hzero.trans (zero_mul _).symm))

end RankGap
