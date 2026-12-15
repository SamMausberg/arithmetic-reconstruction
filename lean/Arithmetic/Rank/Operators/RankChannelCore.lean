import Arithmetic.Rank.Operators.RankChannelOff

/-!
One two-coordinate Kraus operator for each output slot of the selector.
The two off-diagonal corners are the given linear map and its adjoint
reflection. On the diagonal corners rank can grow by at most the number
of these operators.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
open Classical
variable {I J β : Type*} (F : Selector I J)

def probe (p : J × J) : Two J → Option (Two I)
  | .inl j => if p.1 = j then (F.pick p.1 p.2).map (Sum.inl ∘ Prod.fst) else none
  | .inr j => if p.2 = j then (F.pick p.1 p.2).map (Sum.inr ∘ Prod.snd) else none

variable [Fintype J]

def core : Op (Two I) (Two J) := ∑ p : J × J, wire (probe F p)

theorem core_cp [Fintype I] : CP (core F) := cp_sum (fun _ => wire_cp _)

theorem core_rank [Fintype I] [Fintype β] (X : Double I β) :
    (amp β (core F) X).rank ≤ Fintype.card (J × J) * X.rank := by
  rw [core,amp_sum]
  exact (rank_sum _).trans (calc
    _ ≤ ∑ _ : J × J, X.rank := Finset.sum_le_sum (fun p _ => wire_rank _ _)
    _ = _ := by simp)

theorem core_off (Y Z : Mat (I × β)) :
    amp β (core F) (off Y Z) = off (F.amp Y) (F.amp Z) := by
  rw [core,amp_sum]
  ext i j
  rw [Matrix.sum_apply]
  rcases i with ⟨i|i,u⟩ <;> rcases j with ⟨j|j,v⟩
  · apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    cases h : F.pick a b <;> simp [amp_apply,wire,cut,probe,h,slice,off]
    split_ifs <;> simp
  · rw [Finset.sum_eq_single (i,j)]
    · cases h : F.pick i j <;> simp [amp_apply,wire,cut,probe,h,slice,off,Selector.amp]
    · rintro ⟨a,b⟩ _ hab
      by_cases hi : a = i
      · have hj : b ≠ j := fun h => hab (Prod.ext hi h)
        subst i
        cases h : F.pick a b <;> simp [amp_apply,wire,cut,probe,h,hj]
      · simp [amp_apply,wire,cut,probe,hi]
    · simp
  · rw [Finset.sum_eq_single (j,i)]
    · cases h : F.pick j i <;> simp [amp_apply,wire,cut,probe,h,slice,off,Selector.amp]
    · rintro ⟨a,b⟩ _ hab
      by_cases hi : b = i
      · have hj : a ≠ j := fun h => hab (Prod.ext h hi)
        subst i
        cases h : F.pick a b <;> simp [amp_apply,wire,cut,probe,h,hj]
      · simp [amp_apply,wire,cut,probe,hi]
    · simp
  · apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    cases h : F.pick a b <;> simp [amp_apply,wire,cut,probe,h,slice,off]
    split_ifs <;> simp

theorem core_lower [Fintype I] [Fintype β] (X : Double I β) :
    (F.amp (up X)).rank + (F.amp (down X)).rank ≤
    (amp β (core F) X).rank + Fintype.card (J × J) * (diag X).rank := by
  rw [← off_rank,← core_off,amp_split]
  have h : (-diag X).rank = (diag X).rank := by
    simpa using rank_scale (show (-1:ℂ) ≠ 0 by norm_num) (diag X)
  exact (Selector.rank_add _ _).trans (Nat.add_le_add_left
    ((core_rank _ _).trans_eq (congrArg _ h)) _)

end
end RankChannel
