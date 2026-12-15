import Arithmetic.Rank.Operators.RankChannelCopy

/-! The two off-diagonal input matrices contribute their ranks additively. -/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I β : Type*}

def off (Y Z : Mat (I × β)) : Double I β :=
  Matrix.of fun p q => match p.1,q.1 with
    | .inl i,.inr j => Y (i,p.2) (j,q.2)
    | .inr i,.inl j => Zᴴ (i,p.2) (j,q.2)
    | _,_ => 0

def up (X : Double I β) : Mat (I × β) :=
  X.submatrix (Prod.map Sum.inl id) (Prod.map Sum.inr id)

def down (X : Double I β) : Mat (I × β) :=
  (X.submatrix (Prod.map Sum.inr id) (Prod.map Sum.inl id))ᴴ

theorem split (X : Double I β) : X = off (up X) (down X) + diag X := by
  ext i j
  rcases i with ⟨i|i,u⟩ <;> rcases j with ⟨j|j,v⟩ <;>
    simp [off,up,down,diag_apply]

@[simp] theorem diag_off (Y Z : Mat (I × β)) : diag (off Y Z) = 0 := by
  ext i j
  rcases i with ⟨i|i,u⟩ <;> rcases j with ⟨j|j,v⟩ <;> simp [off,diag_apply]

@[simp] theorem off_rank [Fintype I] [Fintype β] (Y Z : Mat (I × β)) :
    (off Y Z).rank = Y.rank + Z.rank := by
  let e := Equiv.sumProdDistrib I I β
  let f := e.trans (Equiv.sumComm (I × β) (I × β))
  have h : Matrix.reindex e f (off Y Z) = Matrix.fromBlocks Y 0 0 Zᴴ := by
    ext i j
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;> rcases j with ⟨j,l⟩|⟨j,l⟩ <;> rfl
  rw [← Matrix.rank_reindex e f,h,NCPoly.rank_fromBlocks,Matrix.rank_conjTranspose]

theorem split_rank [Fintype I] [Fintype β] (X : Double I β) :
    X.rank ≤ (up X).rank + (down X).rank + (diag X).rank := by
  exact calc
    _ = (off (up X) (down X) + diag X).rank := congrArg Matrix.rank (split X)
    _ ≤ _ := by rw [← off_rank]; exact Selector.rank_add _ _

theorem amp_split {J : Type*} (F : Op (Two I) J) (X : Double I β) :
    amp β F (off (up X) (down X)) = amp β F X + amp β F (-(diag X)) := by
  rw [← map_add,show X + -diag X = off (up X) (down X) from
    (congrArg (fun Y => Y + -diag X) (split X)).trans (add_neg_cancel_right _ _)]

end
end RankChannel
