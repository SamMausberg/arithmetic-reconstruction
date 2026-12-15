import Arithmetic.Rank.Profiles.RootLayout

/-! The tested products are exactly the prescribed signed sums. -/
namespace RankGap.Decoder.Layout
open NCPoly Module Transfer
noncomputable section
open scoped Classical

variable {Γ E σ A : Type*} [Ring A]

def pair (X Y : Γ → A) (t : Term Γ) : A :=
  if t.negative then -(readVar X t.left * readVar Y t.right)
  else readVar X t.left * readVar Y t.right

def expression (X Y : Γ → A) (e : Equation Γ) := (e.map (pair X Y)).sum

theorem expression_same (X : Γ → A) (e : Equation Γ) :
    expression X X e = eqValue X e := rfl

theorem expression_copy (X Y : Γ → A) (g : Γ) :
    expression X Y (copy g) = X g - Y g := by
  simp [expression,pair,copy,sub_eq_add_neg]

theorem expression_sum (X Y : Γ → A) (e : Equation Γ) :
    expression X Y e = ∑ j, pair X Y (e.get j) := by
  change (e.map (pair X Y)).sum = ∑ j, (pair X Y ∘ e.get) j
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

theorem expression_aux (X Y : Γ → A) (t : Term Γ) :
    (Mark.term false t.left).row X * (Mark.term t.negative t.right).col Y =
      pair X Y t := by
  cases ht : t.negative <;> simp [Mark.row,Mark.col,pair,ht]

variable (P : Gates Γ E σ) [Fintype Γ] [Fintype E] [Fintype σ]

theorem dot_entry (X Y : Γ → A) (u v : Label Γ E σ) :
    (∑ a : Entries P,
     (leftTag P u (.inl (.inr (.inl a)))).row X *
     (rightTag P v (.inl (.inr (.inl a)))).col Y)
      = expression X Y (sheet P u v) := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single u]
  · rw [Fintype.sum_sigma, Fintype.sum_eq_single v]
    · simp only [leftTag,rightTag, if_true, expression_aux, expression_sum]
    · intro w hw
      exact Finset.sum_eq_zero fun j _ => by simp [rightTag,hw,Mark.col]
  · intro w hw
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun j _ => by
      simp [leftTag,hw,Mark.row]

omit [Fintype Γ] [Fintype E] [Fintype σ] in
theorem dot_obs (X Y : Γ → A) (u v : Label Γ E σ) (h : tested u v) (i : σ) :
    (obsTag P u i).row X * (obsTag P v i).col Y = 0 := by
  by_cases he : u = showAt i
  · simp [obsTag, h i he, Mark.col]
  · simp [obsTag, he, Mark.row]

theorem dot (X Y : Label Γ E σ → Γ → A) (u v : Label Γ E σ) (h : tested u v) :
    (board P).dot X Y u v = expression (X u) (Y v) (sheet P u v) := by
  change (∑ a, (leftTag P u a).row (X u) * (rightTag P v a).col (Y v)) = _
  simp only [Fintype.sum_sum_type]
  rw [dot_entry]
  have hz : (∑ i : σ,
      (leftTag P u (.inl (.inr (.inr i)))).row (X u) *
      (rightTag P v (.inl (.inr (.inr i)))).col (Y v)) = 0 :=
    Finset.sum_eq_zero fun i _ => dot_obs P _ _ u v h i
  rw [hz]
  simp [leftTag,rightTag,Mark.row,Mark.col]

theorem exact_assignment (X : Γ → A) (h : P.Sat X) :
    (board P).Sat (fun _ => X) (fun _ => X) := by
  intro u v huv
  rw [dot P _ _ _ _ huv]
  rcases u with (g|a|i) <;> rcases v with (g'|a'|j) <;>
    first | simp only [sheet, expression_copy, sub_self] <;> done
          | exact h _
          | rfl

end
end RankGap.Decoder.Layout
