import Arithmetic.Rank.Bounds.RankCorrection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reversing the transpose summand
Over an arbitrary field, any idempotent is fixed by a rank-preserving
anti-automorphism. This permits one substitution of exactly the original
size when two opposite products have been recovered from a frame.
-/
namespace RankGap.Decoder
open Module LinearMap Transfer
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coordinate-independent splitting into the two summands of a projection. -/
def splitProj (p : End K V) (hp : p * p = p) :
    V ≃ₗ[K] (LinearMap.range p × LinearMap.range (1-p)) where
  toFun x := (p.rangeRestrict x, (1-p).rangeRestrict x)
  invFun z := z.1.val + z.2.val
  left_inv := by
    intro x
    change p x + (x - p x) = x
    abel
  right_inv := by
    rintro ⟨⟨_, ⟨x, rfl⟩⟩, ⟨_, ⟨y, rfl⟩⟩⟩
    have hpq : p * (1-p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have hqp : (1-p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    have hq : (1-p) * (1-p) = 1-p := by rw [mul_sub, mul_one, hqp, sub_zero]
    apply Prod.ext
    · apply Subtype.ext
      change p (p x + (1-p) y) = p x
      rw [map_add]
      change (p*p) x + (p*(1-p)) y = p x
      rw [hp, hpq, LinearMap.zero_apply, add_zero]
    · apply Subtype.ext
      change (1-p) (p x + (1-p) y) = (1-p) y
      rw [map_add]
      change ((1-p)*p) x + ((1-p)*(1-p)) y = (1-p) y
      rw [hqp, hq, LinearMap.zero_apply, zero_add]
  map_add' := by intro x y; simp
  map_smul' := by intro a x; simp

theorem split_action (p : End K V) (hp : p*p=p) (x : V) :
    splitProj p hp (p x) = ((splitProj p hp x).1, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    change (p*p) x = p x
    rw [hp]
  · apply Subtype.ext
    change ((1-p)*p) x = 0
    rw [sub_mul, one_mul, hp, sub_self, LinearMap.zero_apply]

structure Reversal (p : End K V) where
  rev : End K V →ₗ[K] End K V
  mul : ∀ a b, rev (a*b) = rev b * rev a
  unital : rev 1 = 1
  fix : rev p = p
  bound : ∀ a, rk (rev a) ≤ rk a

variable [FiniteDimensional K V]

theorem same_split {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (p : End K V) (t : End K W) (hp : p*p=p) (ht : t*t=t)
    (h : rk t = rk p) (hc : rk (1-t) = rk (1-p)) :
    ∃ e : V ≃ₗ[K] W, ∀ x, e (p x) = t (e x) := by
  let U := LinearEquiv.ofFinrankEq (LinearMap.range p) (LinearMap.range t) h.symm
  let T := LinearEquiv.ofFinrankEq (LinearMap.range (1-p)) (LinearMap.range (1-t)) hc.symm
  let e := (splitProj p hp).trans ((U.prodCongr T).trans (splitProj t ht).symm)
  refine ⟨e, ?_⟩
  intro x
  apply (splitProj t ht).injective
  rw [split_action]
  simp [e, split_action]

theorem adapt {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (p : End K V) (hp : p*p=p) (t : End K V →ₗ[K] End K W)
    (hm : ∀ a b, t (a*b) = t b * t a) (ht : t 1 = 1) (hr : ∀ a, rk (t a) = rk a) :
    Nonempty (Reversal p) := by
  have htp : t p * t p = t p := by rw [← hm, hp]
  have hq : rk (1 - t p) = rk (1-p) := by simpa only [map_sub, ht] using hr (1-p)
  obtain ⟨e, commute⟩ := same_split p (t p) hp htp (hr p) hq
  let f := e.symm.conj.toLinearMap ∘ₗ t
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · intro a b
    apply LinearMap.ext
    intro x
    change e.symm (t (a*b) (e x)) = e.symm (t b (e (e.symm (t a (e x)))))
    rw [hm, LinearEquiv.apply_symm_apply]
    rfl
  · apply LinearMap.ext
    intro x
    change e.symm (t 1 (e x)) = x
    rw [ht]
    exact e.symm_apply_apply x
  · apply LinearMap.ext
    intro x
    change e.symm (t p (e x)) = p x
    rw [← commute, e.symm_apply_apply]
  · intro a
    change rk (e.symm.toLinearMap ∘ₗ t a ∘ₗ e.toLinearMap) ≤ rk a
    exact (rk_comp_right _ _).trans ((rk_comp_left _ _).trans_eq (hr a))

theorem has_reversal (p : End K V) (hp : p*p=p) : Nonempty (Reversal p) :=
  adapt p hp (W := Module.Dual K V) Module.Dual.transpose (fun _ _ ↦ rfl) rfl
    (fun a ↦ a.finrank_range_dualMap_eq_finrank_range)

namespace Reversal

variable {p : End K V} (R : Reversal p)

omit [FiniteDimensional K V] in
theorem fix_compl : R.rev (1 - p) = 1 - p := by rw [map_sub, R.unital, R.fix]

omit [FiniteDimensional K V] in
theorem near {a b : End K V} {d : ℕ} (h : Near a b d) :
    Near (R.rev a) (R.rev b) d := by
  rw [Near, ← map_sub]
  exact (R.bound _).trans h

end Reversal
end
end RankGap.Decoder
