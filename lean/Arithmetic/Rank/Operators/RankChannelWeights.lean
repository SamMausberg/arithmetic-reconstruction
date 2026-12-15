import Arithmetic.Rank.Operators.RankChannelBuild

/-!
The weighted rank lower bound yields an actual input to the selector at
the very same level, with no larger ratio.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section

theorem weighted {a b e p q r s t : ℕ}
    (hr : 0 < r) (hr' : r ≤ a+b+e) (hs : p+q+(t+1)*e ≤ s) :
    (0 < a ∧ p*r ≤ s*a) ∨ (0 < b ∧ q*r ≤ s*b) ∨ t*r ≤ s := by
  by_contra! h
  obtain ⟨ha,hb,ht⟩ := h
  have ha' : s*a ≤ p*r := by
    rcases Nat.eq_zero_or_pos a with h|h
    · simp [h]
    exact (ha h).le
  have hb' : s*b ≤ q*r := by
    rcases Nat.eq_zero_or_pos b with h|h
    · simp [h]
    exact (hb h).le
  have he : s*e ≤ t*r*e := Nat.mul_le_mul_right _ ht.le
  have h0 := Nat.mul_le_mul_left s hr'
  have h1 := Nat.mul_le_mul_right r hs
  by_cases h : e = 0
  · by_cases h' : a = 0
    · have hh := hb (by omega)
      nlinarith
    · have hh := ha (by omega)
      nlinarith
  · have hh := Nat.mul_pos hr (Nat.pos_of_ne_zero h)
    nlinarith

variable {I J β : Type*} [Fintype I] [Fintype J] [Fintype β]
  (F : Selector I J) {t : ℕ}

theorem recover (ht : Fintype.card J ≤ t) (X : Double I β) (hx : 0 < X.rank) :
    ∃ Y : Mat (I × β), 0 < Y.rank ∧ (F.amp Y).rank * X.rank ≤
      (amp β (make F t) X).rank * Y.rank := by
  classical
  rcases weighted hx (split_rank X) (make_lower F t X) with h|h|h
  · exact ⟨up X,h⟩
  · exact ⟨down X,h⟩
  · have hp : 0 < Fintype.card I * Fintype.card β := by
      have hh := hx.trans_le X.rank_le_card_width
      rw [Fintype.card_prod,Fintype.card_sum,add_mul] at hh
      omega
    refine ⟨1,by rwa [Matrix.rank_one,Fintype.card_prod],?_⟩
    have hm : (F.amp (1 : Mat (I × β))).rank ≤ t * Fintype.card (I × β) := by
      apply (Matrix.rank_le_card_width _).trans
      rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc]
      exact Nat.mul_le_mul_right _ (ht.trans (Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (fun he => by simp [he] at hp))))
    rw [Matrix.rank_one]
    exact (Nat.mul_le_mul_right X.rank hm).trans
      ((mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h))

end
end RankChannel
