import Arithmetic.Arrangements.Curves.ElmEight
import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.Polynomial.Roots

/-! All but finitely many intermediate points may be used. -/
noncomputable section
namespace Elm.Shorter
open Orbit Filter Polynomial
variable {K : Type} [Field K] [Cubic K] [DecidableEq K]

omit [DecidableEq K] in
theorem good : ∀ᶠ P : Pt K in cofinite, ∃ p : Dot K, p.pt = P ∧ p.y ≠ 0 := by
  classical
  let f : K[X] := X^3 + C (c₁ K) * X + C (c₀ K)
  have hf : f ≠ 0 := by
    intro h
    have he := congrArg (fun p : K[X] => p.coeff 3) h
    simp [f,coeff_X_pow,coeff_mul_X] at he
  let F : K → Pt K := fun x =>
    if h : (0:K)^2 = x^3+c₁ K*x+c₀ K then (Dot.pt ⟨x,0,h⟩) else 0
  have hs := ((finite_setOf_isRoot hf).image F).eventually_cofinite_notMem
  filter_upwards [hs,eventually_cofinite_ne (0:Pt K)] with P hp h₀
  obtain ⟨p,rfl⟩ := coords P h₀
  refine ⟨p,rfl,fun h => hp ⟨p.x,?_,?_⟩⟩
  · change f.eval p.x = 0
    simp only [f,eval_add,eval_pow,eval_X,eval_mul,eval_C,←p.h,h]
    norm_num
  · dsimp [F]
    rw [dif_pos (by rw [← p.h,h]),pt_eq]
    exact ⟨rfl,h.symm⟩

theorem separate (T : Pt K) : ∀ᶠ P : Pt K in cofinite, P + P ≠ T := by
  have h₀ : ∀ᶠ P : Pt K in cofinite, P + P ≠ 0 := by
    filter_upwards [good (K:=K)] with P hp
    obtain ⟨p,rfl,hy⟩ := hp
    intro h
    have h' := eq_neg_of_add_eq_zero_left h
    rw [←neg_pt,pt_eq,flip_y] at h'
    exact mul_ne_zero (not_two K) hy ((two_mul p.y).trans (eq_neg_iff_add_eq_zero.mp h'.2))
  by_cases h : ∃ P, P+P = T
  · obtain ⟨Q,rfl⟩ := h
    have hh : ∀ᶠ P : Pt K in cofinite, (P-Q)+(P-Q) ≠ 0 :=
      (Equiv.subRight Q).injective.tendsto_cofinite.eventually h₀
    filter_upwards [hh] with P hp
    exact fun he => hp (by rw [show P-Q+(P-Q) = (P+P)-(Q+Q) by abel,he,sub_self])
  · exact Eventually.of_forall fun P he => h ⟨P,he⟩

theorem generic {t : Dot K} (hy : t.y ≠ 0) :
    ∀ᶠ P : Pt K in cofinite, ∃ p q : Dot K, p.pt = P ∧ q.pt = t.pt - P ∧ Triple p q t := by
  have hq : ∀ᶠ P : Pt K in cofinite, ∃ q : Dot K, q.pt = t.pt - P ∧ q.y ≠ 0 :=
    (Equiv.subLeft t.pt).injective.tendsto_cofinite.eventually good
  filter_upwards [good (K:=K),hq,separate t.pt,eventually_cofinite_ne t.pt,
    eventually_cofinite_ne (-t.pt),eventually_cofinite_ne (t.pt+t.pt),
    eventually_cofinite_ne (0:Pt K)] with P h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨p,rfl,hp⟩ := h₁
  obtain ⟨q,he,hq⟩ := h₂
  have hs : p.pt+q.pt = t.pt := by rw [he]; abel
  refine ⟨p,q,rfl,he,hp,hq,hy,x_ne p q ?_ ?_,x_ne p t h₄ h₅,x_ne q t ?_ ?_,hs⟩
  · exact fun h => h₃ (by rw [←h] at hs; exact hs)
  · intro h
    rw [h,neg_add_cancel] at hs
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hs.symm
  · intro h
    rw [h,add_eq_right] at hs
    exact h₇ hs
  · intro h
    rw [h,←sub_eq_add_neg,sub_eq_iff_eq_add] at hs
    exact h₆ hs

end Elm.Shorter
