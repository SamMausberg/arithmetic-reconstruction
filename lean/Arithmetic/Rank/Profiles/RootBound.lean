import Arithmetic.Rank.Profiles.RootSpot
import Arithmetic.Rank.Orientation.RigOrientation

/-! The complete lower bound from a legal board. -/
namespace RankGap.Decoder
open Module Transfer Scheme
noncomputable section

def spotError (I : Type*) [Fintype I] (d e : ℕ) :=
  2*(orientationCost*d+d)+3*(cellError I d+e)

def readError (I σ : Type*) [Fintype I] [Fintype σ] (d e : ℕ) :=
  Fintype.card σ * spotError I d e + d

namespace Board

variable {Γ I U J σ K V W T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
  (B : Board Γ I U J σ) {v : Private I U J → Vertex K V W} (hv : Matches B.graph v)
  {d e : ℕ} (O : Oriented (B.frame hv) d) (R : Reversal O.p) (Z : T →ₗ[K] W)
  (hz : ∀ i, B.test i → ∀ x, (v i).L (Z x) = 0)
  [Fintype I] [Fintype σ] [FiniteDimensional K V] [FiniteDimensional K W]

include hz in
theorem spot_bound (hd : dimFits O) (i : σ) {A : End K V}
    (hl : Near (B.X hv O R (B.reader i) (B.output i)) A e)
    (hr : Near (B.Y hv O R (B.writer i) (B.output i)) A e) :
    rk (B.part hv O Z i) + rk A ≤ finrank K V + spotError I d e := by
  have h := B.legalRow hv (B.reader i)
  have k := B.legalCol hv (B.writer i)
  have ha := h.posValue O R hd (B.spot i)
  have hb := k.negValue O R hd (B.spot i)
  rw [B.rowRead] at ha
  rw [B.colRead] at hb
  have hm : B.spot i ≠ (B.row (B.reader i)).hub := by
    intro he
    have he' := B.rowRead i
    rw [he, Scheme.hub_tag] at he'
    contradiction
  have hn : B.spot i ≠ (B.col (B.writer i)).hub := by
    intro he
    have he' := B.colRead i
    rw [he, Scheme.hub_tag] at he'
    contradiction
  have hx := B.erased hv O Z hz hd h i (B.rowOff i)
    (hz _ (show B.test (.inr (.inl (B.reader i))) from ⟨i,rfl⟩))
  have hy := B.erased hv O Z hz hd k i (B.colOff i)
    (hz _ (show B.test (.inr (.inr (B.writer i))) from ⟨i,rfl⟩))
  apply (split O R).read_rank _ _ _ hx hy (ha.trans hl) (hb.trans hr)
  · unfold rowPart
    rw [mul_assoc]
    exact (rk_mul_right _ _).trans (h.rowLoss O hm).1
  · unfold rowPart
    rw [mul_assoc]
    exact (rk_mul_right _ _).trans (k.colLoss O hn).1

include hz in
theorem rank_bound (hd : dimFits O) (hi : Function.Injective Z)
    {A : σ → End K V}
    (hl : ∀ i, Near (B.X hv O R (B.reader i) (B.output i)) (A i) e)
    (hr : ∀ i, Near (B.Y hv O R (B.writer i) (B.output i)) (A i) e) :
    finrank K T + (∑ i, rk (A i)) ≤ Fintype.card σ * finrank K V + readError I σ d e := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    B.spot_bound hv O R Z hz hd i (hl i) (hr i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_add] at hs
  have ht := B.rankSpots hv O Z hz hd hi
  unfold readError
  omega

end Board
end
end RankGap.Decoder
