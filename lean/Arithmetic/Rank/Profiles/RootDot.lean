import Arithmetic.Rank.Profiles.RootDecode

/-! Recover every tested dot product with an error linear in the excess dimension. -/
namespace RankGap.Decoder
open Module Transfer NCPoly
noncomputable section

def edgeError (I : Type*) [Fintype I] (d : ℕ) :=
  Fintype.card I * (2 * cellError I d + wireError d) + 2*d

variable {I Γ K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {F : SlotFit I K V W} {d : ℕ}
  (O : Oriented F d) (R : Reversal O.p)

namespace Scheme
variable {S T : Scheme I Γ} {x y : Vertex K V W}
  [FiniteDimensional K V] [FiniteDimensional K W]

theorem Legal.product (h : S.Legal false F x) (k : T.Legal true F y)
    (hz : T.tag S.hub = .empty) (i : I) :
    Near (pos O R x S.hub i * neg O R y T.hub i)
      ((split O R).join (rowPart O x S.hub i * colPart O y T.hub i)
        (rowPart O y T.hub i * colPart O x S.hub i)) (wireError d) := by
  by_cases hi : i = S.hub
  · subst i
    obtain ⟨ha,hb⟩ := k.blank O hz
    simp [neg, rowPart, colPart, ha, hb, Near]
  obtain ⟨ha,hb⟩ := h.rowLoss O hi
  unfold wireError
  rw [two_mul]
  apply (split O R).join_prod_near
  · unfold rowPart
    rw [mul_assoc]
    exact (rk_mul_right _ _).trans ha
  · unfold colPart
    rw [← mul_assoc]
    exact (rk_mul_left _ _).trans hb

variable [Fintype I]

theorem Legal.dot (hd : dimFits O) (h : S.Legal false F x) (k : T.Legal true F y)
    (hz : T.tag S.hub = .empty) (ha : x.apart y) :
    rk (∑ i, (S.tag i).row (S.rowValues O R x) * (T.tag i).col (T.colValues O R y))
      ≤ edgeError I d := by
  have ht (i : I) := (((h.posValue O R hd i).symm.mul
      (k.negValue O R hd i).symm).trans (h.product O R k hz i))
  have hn := sum_near Finset.univ ht
  rw [← (split O R).join_sum, Finset.card_univ] at hn
  have hz' := (split O R).join_near
    (aggregate_parts O hd h.aux ha.1 S.hub T.hub)
    (aggregate_parts O hd k.aux ha.2 T.hub S.hub)
  rw [Split.join_zero] at hz'
  simpa only [Near, sub_zero, edgeError, two_mul] using hn.trans hz'

end Scheme

namespace Board

variable {U J σ : Type*} (B : Board Γ I U J σ)
  {v : Private I U J → Vertex K V W} (hv : Matches B.graph v)

def frame (hv : Matches B.graph v) : SlotFit I K V W where
  v z := v (.inl z)
  fit := fun _ _ h g => hv _ _ (fun t => h (Sum.inl.inj t)) g

theorem legalRow (u : U) :
    (B.row u).Legal false (B.frame hv) (v (.inr (.inl u))) := by
  intro z hz
  exact ⟨hv _ _ (by simp) (fun h => h hz), hv _ _ (by simp) (fun h => h hz)⟩

theorem legalCol (j : J) :
    (B.col j).Legal true (B.frame hv) (v (.inr (.inr j))) := by
  intro z hz
  exact ⟨hv _ _ (by simp) (fun h => h hz), hv _ _ (by simp) (fun h => h hz)⟩

include hv in
theorem tested {u : U} {j : J} (h : B.check u j) :
    (v (.inr (.inl u))).apart (v (.inr (.inr j))) := by
  exact ⟨hv _ _ (by simp) (fun g => g h), hv _ _ (by simp) (fun g => g h)⟩

variable (O : Oriented (B.frame hv) d) (R : Reversal O.p)

def X (u : U) := (B.row u).rowValues O R (v (.inr (.inl u)))
def Y (j : J) := (B.col j).colValues O R (v (.inr (.inr j)))

theorem approx [Fintype I] [FiniteDimensional K V] [FiniteDimensional K W]
    (hd : dimFits O) : B.Approx (B.X hv O R) (B.Y hv O R) (edgeError I d) := by
  intro u j h
  exact (B.legalRow hv u).dot O R hd (B.legalCol hv j) (B.apartCol u j) (B.tested hv h)

end Board
end
end RankGap.Decoder
