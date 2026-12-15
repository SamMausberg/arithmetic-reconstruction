import Arithmetic.Rank.Operators.RankChannelOp

/-!
A partial coordinate map gives a one-Kraus completely positive map.
The rank bound on every amplification is one, regardless of replication.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I J L β : Type*}

def wire (f : J → Option I) : Op I J where
  toFun X := cut X f f
  map_add' X Y := by
    ext i j
    cases h : f i <;> cases h' : f j <;> simp [cut,h,h']
  map_smul' a X := by
    ext i j
    cases h : f i <;> cases h' : f j <;> simp [cut,h,h']

def route (f : J → Option I) (p : J × β) : Option (I × β) :=
  (f p.1).map (fun i => (i,p.2))

theorem amp_wire (f : J → Option I) (X : Mat (I × β)) :
    amp β (wire f) X = cut X (route f) (route f) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  cases h : f i <;> cases h' : f j <;> simp [amp_apply,wire,cut,route,h,h',slice]

theorem sandwich [Fintype I] [DecidableEq I] (f : J → Option I) (X : Mat I) :
    let B : Matrix J I ℂ := Matrix.of fun j i => if f j = some i then 1 else 0
    wire f X = B * X * Bᴴ := by
  intro B
  have h (i : J) (j : I) : (B*X) i j = (f i).elim 0 (fun r => X r j) := by
    cases he : f i <;> simp [B,Matrix.mul_apply,he,ite_mul]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [h]
  cases hi : f i <;> cases hj : f j <;> simp [wire,cut,hi,hj,B,mul_ite]

theorem wire_cp [Fintype I] [Fintype J] (f : J → Option I) : CP (wire f) := by
  classical
  intro β _ X hx
  rw [amp_wire]
  change (wire (route f) X).PosSemidef
  rw [sandwich]
  exact hx.mul_mul_conjTranspose_same _

theorem wire_rank [Fintype I] [Fintype J] [Fintype β] (f : J → Option I)
    (X : Mat (I × β)) : (amp β (wire f) X).rank ≤ X.rank := by
  rw [amp_wire]
  exact cut_rank _ _ _

def left (I L : Type*) : I ⊕ L → Option I
  | .inl i => some i
  | .inr _ => none

def right (I L : Type*) : I ⊕ L → Option L
  | .inr j => some j
  | .inl _ => none

def direct (F : Op I J) (G : Op I L) : Op I (J ⊕ L) :=
  (wire (left J L)).comp F + (wire (right J L)).comp G

theorem direct_apply (F : Op I J) (G : Op I L) (X : Mat I) :
    direct F G X = Matrix.fromBlocks (F X) 0 0 (G X) := by
  ext i j
  cases i <;> cases j <;> simp [direct,wire,cut,left,right]

theorem direct_cp [Fintype I] [Fintype J] [Fintype L] {F : Op I J} {G : Op I L}
    (h : CP F) (k : CP G) : CP (direct F G) :=
  ((wire_cp _).comp h).add ((wire_cp _).comp k)

theorem direct_trace [Fintype J] [Fintype L] (F : Op I J) (G : Op I L) (X : Mat I) :
    (direct F G X).trace = (F X).trace + (G X).trace := by
  simp [direct_apply,Matrix.trace,Fintype.sum_sum_type]

theorem direct_rank [Fintype J] [Fintype L] [Fintype β]
    (F : Op I J) (G : Op I L) (X : Mat (I × β)) :
    (amp β (direct F G) X).rank = (amp β F X).rank + (amp β G X).rank := by
  let e := Equiv.sumProdDistrib J L β
  have h : Matrix.reindex e e (amp β (direct F G) X) =
      Matrix.fromBlocks (amp β F X) 0 0 (amp β G X) := by
    ext i j
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;> rcases j with ⟨j,l⟩|⟨j,l⟩ <;>
      simp [e,amp_apply,direct_apply]
  rw [← Matrix.rank_reindex e e,h,NCPoly.rank_fromBlocks]

end
end RankChannel
