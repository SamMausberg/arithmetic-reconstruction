import Arithmetic.Rank.Operators.RankLinearPad

/-!
Reserve two input rows for a reference square and independent coefficients.
The auxiliary row carries the horizontal span of the reference and data.
The error selector reads all coordinates not used for either purpose.
-/
namespace RankLinear
open RankUniversal.Postfix Selector
noncomputable section
variable {α β K : Type*} [Field K]

abbrev Index (α : Type*) := Option (Option (α × α))

abbrev atRef : Index α := none
abbrev atRow : Index α := some none
abbrev slot (i j : α) : Index α := some (some (i,j))

def row (α : Type*) : Selector (Index α) (Index α) where
  pick
    | some none,none => some (atRef,atRef)
    | some none,some j => some (atRow,some j)
    | _,_ => none

def spare (α : Type*) : Selector (Index α) (Index α) where
  pick
    | none,none => none
    | some none,some _ => none
    | i,j => some (i,j)

abbrev Input (α β K : Type*) := Matrix (Index α × β) (Index α × β) K

def refBlock (X : Input α β K) : Matrix β β K :=
  X.submatrix (fun u => (atRef,u)) (fun v => (atRef,v))

variable [Fintype α] [Fintype β]

theorem ref_le (X : Input α β K) : (refBlock X).rank ≤ ((row α).amp X).rank :=
  sampled_le ((row α).amp X) (fun u => (atRow,u)) (fun v => (atRef,v))

theorem row_le (X : Input α β K) : ((row α).amp X).rank ≤ Fintype.card β := by
  let Y := ((row α).amp X).submatrix (fun u => (atRow,u)) id
  let f : Index α × β → Option β
    | (some none,u) => some u
    | _ => none
  have he : (row α).amp X = cut Y f some := by
    ext ⟨_|(_|p),u⟩ ⟨j,v⟩ <;> rfl
  rw [he]
  exact (cut_rank Y _ _).trans Y.rank_le_card_height

theorem input_le (X : Input α β K) :
    X.rank ≤ (refBlock X).rank + ((row α).amp X).rank + ((spare α).amp X).rank := by
  let f : Index α × β → Option β
    | (none,u) => some u
    | _ => none
  let g : Index α × β → Option (Index α × β)
    | (none,_) => none
    | p => some p
  let A := cut (refBlock X) f f
  let B := cut ((row α).amp X) some g
  have he : X = A + B + (spare α).amp X := by
    ext i j
    rcases i with ⟨_|(_|p),u⟩ <;> rcases j with ⟨_|(_|q),v⟩ <;>
      simp [A,B,f,g,cut,amp,row,spare,refBlock,atRef,atRow]
  exact calc
    X.rank = (A + B + (spare α).amp X).rank := congrArg Matrix.rank he
    _ ≤ _ := (rank_add _ _).trans (Nat.add_le_add_right
      ((rank_add A B).trans (Nat.add_le_add (cut_rank _ _ _) (cut_rank _ _ _))) _)

end
end RankLinear
