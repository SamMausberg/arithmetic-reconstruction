import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

import Mathlib.FieldTheory.Separable

/-! A smooth short Weierstrass equation in any characteristic other
than two. A choice of coordinates puts all computations in one affine chart. -/
noncomputable section
namespace Elm
open WeierstrassCurve WeierstrassCurve.Affine
class Cubic (K : Type) [Field K] where
  lin : K
  cst : K
  two : (2 : K) ≠ 0
  regular : 4 * lin ^ 3 + 27 * cst ^ 2 ≠ 0

abbrev c₁ (K : Type) [Field K] [Cubic K] := Cubic.lin (K:=K)
abbrev c₀ (K : Type) [Field K] [Cubic K] := Cubic.cst (K:=K)
theorem not_two (K : Type) [Field K] [Cubic K] : (2 : K) ≠ 0 := Cubic.two
theorem regular (K : Type) [Field K] [Cubic K] : 4*c₁ K^3 + 27*c₀ K^2 ≠ 0 := Cubic.regular

variable {K : Type} [Field K] [Cubic K]
def E (K : Type) [Field K] [Cubic K] : WeierstrassCurve.Affine K := ⟨0,0,0,c₁ K,c₀ K⟩
abbrev R (K : Type) [Field K] [Cubic K] := (E K).CoordinateRing
abbrev Pt (K : Type) [Field K] [Cubic K] := (E K).Point

theorem eqn (x y : K) : (E K).Equation x y ↔ y^2 = x^3+c₁ K*x+c₀ K := by
  simp only [equation_iff,E]
  ring_nf

theorem no_multi {x : K} (h : x^3 + c₁ K*x + c₀ K = 0) : 3*x^2 + c₁ K ≠ 0 := by
  intro he
  apply regular K
  linear_combination (4*c₁ K^2 + 3*x*(2*c₁ K*x-3*c₀ K))*he - 9*(2*c₁ K*x-3*c₀ K)*h

theorem ok {x y : K} (h : y^2 = x^3+c₁ K*x+c₀ K) : (E K).Nonsingular x y := by
  refine (nonsingular_iff' ..).mpr ⟨(eqn x y).mpr h,?_⟩
  by_cases hy : y = 0
  · have hx := no_multi (x:=x) (by rw [← h,hy]; ring)
    exact Or.inl (by simpa [E,neg_add_rev,add_comm] using neg_ne_zero.mpr hx)
  · exact Or.inr (by simpa [E] using mul_ne_zero (not_two K) hy)

structure Dot (K : Type) [Field K] [Cubic K] where
  x : K
  y : K
  h : y^2 = x^3+c₁ K*x+c₀ K

def Dot.pt (p : Dot K) : Pt K := .some (ok p.h)
def Dot.flip (p : Dot K) : Dot K := ⟨p.x,-p.y,by rw [neg_sq,p.h]⟩

@[simp] theorem flip_x (p : Dot K) : p.flip.x = p.x := rfl
@[simp] theorem flip_y (p : Dot K) : p.flip.y = -p.y := rfl
@[simp] theorem flip_flip (p : Dot K) : p.flip.flip = p := by
  cases p; simp [Dot.flip]

theorem pt_eq (p q : Dot K) : p.pt = q.pt ↔ p.x = q.x ∧ p.y = q.y := by
  simp [Dot.pt]

@[simp] theorem neg_pt (p : Dot K) : p.flip.pt = -p.pt := by
  simp [Dot.pt,Point.neg_some,E,negY]

theorem coords (P : Pt K) (h : P ≠ 0) : ∃ p : Dot K, p.pt = P := by
  rcases P with _|@⟨x,y,hp⟩
  · exact (h rfl).elim
  exact ⟨⟨x,y,(eqn x y).mp hp.1⟩,rfl⟩

theorem x_ne (p q : Dot K) (h : p.pt ≠ q.pt) (g : p.pt ≠ -q.pt) : p.x ≠ q.x := by
  intro he
  have hh := Y_eq_of_X_eq (ok p.h).1 (ok q.h).1 he
  rcases hh with h₁|h₂
  · exact h ((pt_eq p q).mpr ⟨he,h₁⟩)
  · rw [← neg_pt] at g
    exact g ((pt_eq _ _).mpr ⟨he,by simpa [E,negY] using h₂⟩)

variable [DecidableEq K]
def twice (x : K) : K := x^4 - 2*c₁ K*x^2 - 8*c₀ K*x + c₁ K^2

omit [DecidableEq K] in
theorem y_ne_neg (p : Dot K) (hy : p.y ≠ 0) : p.y ≠ (E K).negY p.x p.y := by
  simp only [negY,E,zero_mul,sub_zero]
  intro e
  exact mul_ne_zero (not_two K) hy ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp e))

theorem double (p q : Dot K) (hy : p.y ≠ 0) (h : p.pt+p.pt = q.pt) :
    q.x = twice p.x / (4*p.y^2) := by
  have he := y_ne_neg p hy
  rw [Dot.pt,Point.add_self_of_Y_ne he,Dot.pt, Point.some.injEq] at h
  obtain ⟨hx,_⟩ := h
  rw [←hx,slope_of_Y_ne rfl he]
  have h₂ := not_two K
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2*2 from by ring]; exact mul_ne_zero h₂ h₂
  simp only [E,negY,addX,twice,zero_mul,sub_zero,mul_zero,add_zero]
  rw [div_pow,show (p.y - -p.y)^2 = 4*p.y^2 from by ring]
  apply (eq_div_iff (mul_ne_zero h₄ (pow_ne_zero 2 hy))).mpr
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (mul_ne_zero h₄ (pow_ne_zero 2 hy))]
  linear_combination -8*p.x*p.h

end Elm
