import Arithmetic.Rank.Rational.KneserProduct

/-!
# Common inputs where the intersection identities hold without error

For a family of maps of low rank one can erase a common set of input
directions at the cost of the sum of their ranks.
-/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section
open scoped Classical

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem vN_regular (T : End K W) : ∃ R : End K W, T*R*T=T := by
  obtain ⟨A,hA⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨R,hR⟩ := A.exists_extend
  refine ⟨R,?_⟩
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hR (T.rangeRestrict x)
  change R (T x) = _ at he
  rw [End.mul_apply,End.mul_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hA (T.rangeRestrict x))

def invOn (T : End K W) := (vN_regular T).choose

theorem invOn_spec (T : End K W) : T * invOn T * T = T := (vN_regular T).choose_spec

variable [FiniteDimensional K W]

theorem cut_common {ι : Type*} (D : Finset ι) (R : ι → End K W) {b : ℕ}
    (h : ∀ i ∈ D, rk (R i) ≤ b) :
    ∃ X : End K W, Near X 1 (D.card*b) ∧ ∀ i ∈ D, R i * X = 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,by simp [Near],by simp⟩
  | @insert i D hi ih =>
    obtain ⟨X,hx,hz⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    let T := R i*X
    let Y := 1-invOn T*T
    have he : Near Y 1 b := by
      rw [Near,show Y - 1 = -(invOn T*T) by unfold Y; abel,rk_neg]
      exact (rk_mul_right _ _).trans ((rk_mul_left (R i) X).trans (h i (mem_insert_self _ _)))
    refine ⟨X*Y,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.succ_mul]
      simpa only [mul_one] using hx.mul he
    intro j hj
    rw [←mul_assoc]
    rcases mem_insert.mp hj with rfl|hj
    · change T*Y=0
      rw [show Y=1-invOn T*T from rfl,mul_sub,mul_one,←mul_assoc,invOn_spec,sub_self]
    rw [hz _ hj,zero_mul]

variable {α : Type*} [DecidableEq α] {E A B C : Finset α}
    {m n : ℕ} {P : Finset α → End K W}

theorem Family.dual_deficit (F : Family E m n P) (hm : 0 < m) (ht : 2*m < E.card)
    (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (hab : Disjoint A B) (hs : C ⊆ A ∪ B) :
    rk (P C*(P A+P B)-P C) ≤ (m+m)*(m*finrank K W-E.card*n) := by
  have h := (F.flip.deficit hm ht ha hb hc hab hs).2
  rw [Subspace.dual_finrank_eq] at h
  rw [rk,← LinearMap.finrank_range_dualMap_eq_finrank_range]
  change rk (Dual.transpose (P C*(P A+P B)-P C)) ≤ _
  rw [map_sub]
  change rk (Dual.transpose (P A + P B) * (P C).dualMap - (P C).dualMap) ≤ _
  rw [map_add]
  exact h

end
end RankGap.Kneser
