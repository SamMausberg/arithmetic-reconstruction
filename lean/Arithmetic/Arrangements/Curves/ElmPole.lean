import Arithmetic.Arrangements.Curves.ElmRing
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! Pole weight via the polynomial norm. -/
noncomputable section
namespace Elm
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Module
variable {K : Type} [Field K] [Cubic K]

instance free_base (K : Type) [Field K] [Cubic K] : Module.Free K[X] (R K) :=
  Module.Free.of_basis (CoordinateRing.basis _)

def pole (u : R K) := (Algebra.norm K[X] u).degree

def comb (p q : K[X]) : R K := p • (1 : R K) + q • Y₀ K

theorem split (u : R K) : ∃ p q, comb p q = u := exists_smul_basis_eq u

theorem pole_comb (p q : K[X]) :
    pole (comb p q) = max (2 • p.degree) (2 • q.degree + 3) :=
  degree_norm_smul_basis p q

theorem pole_mul (a b : R K) : pole (a*b) = pole a + pole b := by
  rw [pole,map_mul,degree_mul]; rfl

@[simp] theorem pole_one (K : Type) [Field K] [Cubic K] : pole (1 : R K) = 0 := by
  rw [pole,map_one,degree_one]

@[simp] theorem pole_zero (K : Type) [Field K] [Cubic K] : pole (0 : R K) = ⊥ := by
  rw [pole,Algebra.norm_zero,degree_zero]

theorem comb_add (a b p q : K[X]) :
    comb (a+p) (b+q) = comb a b + comb p q := by simp [comb,add_smul,add_add_add_comm]

theorem comb_smul (x : K) (p q : K[X]) : comb (x • p) (x • q) = x • comb p q := by
  simp [comb,smul_assoc,smul_add]

theorem pole_add (a b : R K) : pole (a+b) ≤ max (pole a) (pole b) := by
  obtain ⟨p,q,rfl⟩ := split a
  obtain ⟨r,s,rfl⟩ := split b
  rw [← comb_add,pole_comb,pole_comb,pole_comb]
  refine max_le ?_ ?_
  · rcases le_total p.degree r.degree with h|h
    · exact le_max_of_le_right (le_max_of_le_left
        (nsmul_le_nsmul_right ((degree_add_le p r).trans (max_eq_right h).le) 2))
    · exact le_max_of_le_left (le_max_of_le_left
        (nsmul_le_nsmul_right ((degree_add_le p r).trans (max_eq_left h).le) 2))
  · rcases le_total q.degree s.degree with h|h
    · exact le_max_of_le_right (le_max_of_le_right
        (add_le_add_right (nsmul_le_nsmul_right ((degree_add_le q s).trans (max_eq_right h).le) 2) _))
    · exact le_max_of_le_left (le_max_of_le_right
        (add_le_add_right (nsmul_le_nsmul_right ((degree_add_le q s).trans (max_eq_left h).le) 2) _))

theorem pole_smul (x : K) (u : R K) : pole (x • u) ≤ pole u := by
  obtain ⟨p,q,rfl⟩ := split u
  rw [← comb_smul,pole_comb,pole_comb]
  exact max_le_max (nsmul_le_nsmul_right (degree_smul_le _ _) _)
    (add_le_add_right (nsmul_le_nsmul_right (degree_smul_le _ _) _) _)

theorem pole_const (x : K) : pole (c x) ≤ 0 := by
  simpa [Algebra.smul_def,c] using pole_smul x (1 : R K)

theorem pole_sub (a b : R K) : pole (a-b) ≤ max (pole a) (pole b) := by
  rw [sub_eq_add_neg]
  exact (pole_add a _).trans (max_le_max le_rfl (by simpa using pole_smul (-1:K) b))

@[simp] theorem pole_horiz (a : K) : pole (horiz a) = 2 := by
  have h : horiz a = comb (X-C a) 0 := by
    rw [←lineX,comb,zero_smul,add_zero,smul,mul_one]; rfl
  rw [h,pole_comb,degree_X_sub_C,degree_zero]
  simp

@[simp] theorem pole_vert (a : K) : pole (vert a) = 3 := by
  have h : vert a = comb (-C a) 1 := by
    rw [comb,one_smul,neg_smul,smul,mul_one,vert,sub_eq_neg_add]; rfl
  rw [h,pole_comb,degree_neg,degree_one]
  have hp : (2:ℕ) • (C a).degree ≤ 0 := by simpa using nsmul_le_nsmul_right (degree_C_le (a := a)) 2
  rw [max_eq_right (hp.trans (by norm_num))]
  simp

@[simp] theorem pole_x (K : Type) [Field K] [Cubic K] : pole (X₀ K) = 2 := by
  simpa [horiz,c] using pole_horiz (0:K)
@[simp] theorem pole_y (K : Type) [Field K] [Cubic K] : pole (Y₀ K) = 3 := by
  simpa [vert,c] using pole_vert (0:K)

def plain (K : Type) [Field K] [Cubic K] (d : ℕ) : Submodule K (R K) where
  carrier := {u | pole u ≤ d}
  zero_mem' := (pole_zero K).le.trans bot_le
  add_mem' := fun {a b} ha hb => (pole_add a b).trans (max_le ha hb)
  smul_mem' := fun x u h => (pole_smul x u).trans h

def pointed (p : Dot K) (d : ℕ) : Submodule K (R K) :=
  plain K (d+1) ⊓ LinearMap.ker (ev p).toLinearMap

theorem plain_iff (u : R K) (d : ℕ) : u ∈ plain K d ↔ pole u ≤ d := Iff.rfl
theorem pointed_iff (u : R K) (p : Dot K) (d : ℕ) :
    u ∈ pointed p d ↔ pole u ≤ ↑(d+1) ∧ ev p u = 0 := Iff.rfl

end Elm
