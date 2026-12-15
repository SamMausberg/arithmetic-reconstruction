import Arithmetic.Rank.Rational.KneserBound
import Arithmetic.Rank.Rational.KneserBalance

/-! Equality determines the product of any two projections from the
intersection of their labels alone. -/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E A B C D S : Finset α} {m n : ℕ}
    {P : Finset α → End K W}

theorem transpose_inj (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    Function.Injective (Dual.transpose : End K W →ₗ[K] End K (Dual K W)) := by
  intro x y h
  have hz : (x-y).dualMap = 0 := by
    change Dual.transpose (x-y) = _
    rw [map_sub,h,sub_self]
  have hr := (x-y).finrank_range_dualMap_eq_finrank_range
  rw [hz,LinearMap.range_zero,finrank_bot] at hr
  exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr.symm))

omit [DecidableEq α] [FiniteDimensional K W] in
theorem Family.flip (F : Family E m n P) :
    Family E m n (fun A => (P A).dualMap) := by
  refine ⟨fun A ha => ?_,fun A ha => ?_, fun A B ha hb h => ?_⟩
  · exact congrArg (fun T : End K W => T.dualMap) (F.1 A ha)
  · exact (P A).finrank_range_dualMap_eq_finrank_range.trans (F.2.1 A ha)
  · change Dual.transpose (P B * P A) = _
    rw [F.2.2 _ _ hb ha h.symm, map_zero]

structure Tight (E : Finset α) (m n : ℕ) (P : Finset α → End K W) : Prop where
  F : Family E m n P
  pos : 0 < m
  space : 2*m < E.card
  dim : E.card*n = m*finrank K W

namespace Tight

variable (T : Tight E m n P)
include T

omit [DecidableEq α] in
omit [FiniteDimensional K W] in
theorem flip : Tight E m n (fun A => (P A).dualMap) :=
  ⟨T.F.flip,T.pos,T.space,by rw [Subspace.dual_finrank_eq, T.dim]⟩

theorem left (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (hab : Disjoint A B) (hs : C ⊆ A ∪ B) : (P A + P B)*P C = P C := by
  have h := (T.F.span T.pos T.space ha hb hc hab hs).2 T.dim
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := h (show P C x ∈ LinearMap.range (P C) from ⟨x,rfl⟩)
  rw [End.mul_apply,←hy]
  exact LinearMap.congr_fun (T.F.joint ha hb hab).1 y

theorem right (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (hab : Disjoint A B) (hs : C ⊆ A ∪ B) : P C*(P A + P B) = P C := by
  apply transpose_inj K W
  change Dual.transpose (P A + P B) * (P C).dualMap = (P C).dualMap
  rw [map_add]
  exact T.flip.left ha hb hc hab hs


theorem balanced : Balanced E m P (fun A B => P A * P B) where
  space := T.space
  right ha hb hc hd hs := by rw [←mul_add,T.right ha hb hc hd hs]
  left ha hb hc hd hs := by rw [←add_mul,T.left ha hb hc hd hs]

theorem same (ha : Good E m A) (hb : Good E m B) (hc : Good E m C) (hd : Good E m D)
    (h : A ∩ B = C ∩ D) : P A * P B = P C * P D :=
  T.balanced.same ha hb hc hd h

theorem comm (ha : Good E m A) (hb : Good E m B) :
    P A * P B = P B * P A := T.balanced.comm ha hb

end Tight
end
end RankGap.Kneser
