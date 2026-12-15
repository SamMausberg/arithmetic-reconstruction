import Arithmetic.Rank.Operators.RankChannelCore

/-!
Complete each two-coordinate probe to trace preservation on the diagonal.
On off-diagonal input this reserve vanishes.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
open Classical
variable {I J β : Type*} (F : Selector I J)

def remaining (p : J × J) (x : Two I) : Option (Two I) :=
  match F.pick p.1 p.2 with
  | none => some x
  | some (a,b) => if x = Sum.inl a ∨ x = Sum.inr b then none else some x

theorem retain [Fintype I] [Fintype J] (p : J × J) (X : Mat (Two I)) :
    (wire (probe F p) X).trace + (wire (remaining F p) X).trace = X.trace := by
  rcases p with ⟨j,k⟩
  cases h : F.pick j k with
  | none =>
    simp [Matrix.trace,Fintype.sum_sum_type,wire,cut,probe,remaining,h,ite_self]
  | some z =>
    rcases z with ⟨a,b⟩
    have h₁ : (wire (probe F (j,k)) X).trace =
        X (.inl a) (.inl a) + X (.inr b) (.inr b) := by
      rw [Matrix.trace,Fintype.sum_sum_type]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [wire,cut,probe,h]
        · intro i _ hi
          simp [wire,cut,probe,hi.symm]
        · simp
      · rw [Finset.sum_eq_single k]
        · simp [wire,cut,probe,h]
        · intro i _ hi
          simp [wire,cut,probe,hi.symm]
        · simp
    have h₂ (i : Two I) :
        (if i = .inl a then X i i else 0) + (if i = .inr b then X i i else 0) +
        wire (remaining F (j,k)) X i i = X i i := by
      cases i with
      | inl i => by_cases hi : i = a <;> simp [wire,cut,remaining,h,hi]
      | inr i => by_cases hi : i = b <;> simp [wire,cut,remaining,h,hi]
    rw [h₁]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h₂ i)
    simpa [Finset.sum_add_distrib,Matrix.trace] using he

variable [Fintype J]

def reserve : Op (Two I) (Two I) :=
  (∑ p : J × J, wire (remaining F p)).comp (dephase I)

theorem reserve_cp [Fintype I] : CP (reserve F) :=
  (cp_sum (fun _ => wire_cp _)).comp dephase_cp

theorem reserve_off (Y Z : Mat (I × β)) : amp β (reserve F) (off Y Z) = 0 := by
  rw [reserve,amp_comp]
  change amp β _ (diag (off Y Z)) = 0
  rw [diag_off,map_zero]

theorem core_trace [Fintype I] (X : Mat (Two I)) :
    (core F X).trace + (reserve F X).trace = Fintype.card (J × J) * X.trace := by
  have he (p : J × J) :
      (wire (remaining F p) (dephase I X)).trace = (wire (remaining F p) X).trace := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,wire,LinearMap.coe_mk,AddHom.coe_mk,cut,Matrix.of_apply]
    cases h : remaining F p i with
    | none => rfl
    | some z => cases z <;> simp [dephase,direct_apply,wire,cut]
  rw [core,reserve,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.sum_apply,
    Matrix.trace_sum,Matrix.trace_sum,← Finset.sum_add_distrib]
  simp_rw [he,retain]
  simp

end
end RankChannel
