import Arithmetic.Rank.Operators.RankChannelWire

/-! Dephasing and repetition, with exact rank and trace identities. -/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I β : Type*}

def copyOne (I : Type*) {q : ℕ} (i : Fin q) : Fin q × I → Option I :=
  fun p => if p.1 = i then some p.2 else none

def copies (I : Type*) (q : ℕ) : Op I (Fin q × I) :=
  ∑ i : Fin q, wire (copyOne I i)

theorem copies_cp [Fintype I] (q : ℕ) : CP (copies I q) :=
  cp_sum (fun _ => wire_cp _)

theorem copies_apply (q : ℕ) (X : Mat I) (p r : Fin q × I) :
    copies I q X p r = if p.1 = r.1 then X p.2 r.2 else 0 := by
  rw [copies,LinearMap.sum_apply,Matrix.sum_apply,Finset.sum_eq_single p.1]
  · by_cases h : p.1 = r.1 <;> simp [wire,cut,copyOne,h,eq_comm]
  · intro i _ hi
    simp [wire,cut,copyOne,hi.symm]
  · simp

theorem copies_trace [Fintype I] (q : ℕ) (X : Mat I) :
    (copies I q X).trace = q * X.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,copies_apply]

theorem copies_rank [Fintype I] [Fintype β] (q : ℕ) (X : Mat (I × β)) :
    (amp β (copies I q) X).rank = q * X.rank := by
  let F : Selector I I := ⟨fun i j => some (i,j)⟩
  have h : amp β (copies I q) X = (F.copies q).amp X := by
    ext ⟨⟨i,u⟩,v⟩ ⟨⟨j,w⟩,z⟩
    by_cases he : i = j <;>
      simp [copies_apply,amp_apply,F,Selector.copies,Selector.amp,slice,he]
  rw [h,Selector.copies_rank]
  rfl

abbrev Two (I : Type*) := I ⊕ I
abbrev Double (I β : Type*) := Mat (Two I × β)

def dephase (I : Type*) : Op (Two I) (Two I) :=
  direct (wire (some ∘ Sum.inl)) (wire (some ∘ Sum.inr))

theorem dephase_cp [Fintype I] : CP (dephase I) := direct_cp (wire_cp _) (wire_cp _)

theorem dephase_trace [Fintype I] (X : Mat (Two I)) : (dephase I X).trace = X.trace := by
  rw [dephase,direct_trace]
  simp [wire,Matrix.trace,Fintype.sum_sum_type,cut]

def diag (X : Double I β) := amp β (dephase I) X

theorem diag_apply (X : Double I β) (p q : Two I × β) :
    diag X p q = match p.1,q.1 with
      | .inl _,.inl _ => X p q
      | .inr _,.inr _ => X p q
      | _,_ => 0 := by
  rcases p with ⟨i|i,u⟩ <;> rcases q with ⟨j|j,v⟩ <;>
    simp [diag,amp_apply,dephase,direct_apply,wire,cut,slice]

end
end RankChannel
