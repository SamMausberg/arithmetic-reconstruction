import Arithmetic.Bases.RankFour.MFourSplit

/-! Choose the first two rows by multiple symmetric basis exchange. -/
noncomputable section
open Set
namespace Rota.FourSlots
open Delta
variable {α : Type*} {E X S T : Set α} {R : Rank α}

lemma split_sum (h : R S + R T = R (S ∪ T)) (A : Set α) :
    R A ≤ R.over S A + R.over T A := by
  have h₁ := R.over_add S A
  have h₂ := R.over_add T A
  have h₃ := R.mono (show A ⊆ (S ∪ A) ∩ (T ∪ A) from
    subset_inter subset_union_right subset_union_right)
  have h₄ := R.mono (show S ∪ T ⊆ (S ∪ A) ∪ (T ∪ A) from
    union_subset_union subset_union_left subset_union_left)
  have h₅ := R.sub (S ∪ A) (T ∪ A)
  omega

lemma over_increment (R : Rank α) (S A : Set α) (x : α) :
    R.over S (insert x A) + R A ≤ R.over S A + R (insert x A) := by
  have h := R.dim_insert (show A ⊆ S ∪ A from subset_union_right) x
  have h₁ := R.over_add S A
  have h₂ := R.over_add S (insert x A)
  rw [union_insert] at h₂
  omega

lemma split_line (hn : R univ = 4) (h : R (S ∪ T) = 4)
    (hs : R S ≤ 2) (ht : R T ≤ 2) :
    R S = 2 ∧ R T = 2 ∧ (∀ A, R.over S A ≤ 2) ∧ (∀ A, R.over T A ≤ 2) ∧
      (∀ A, R A ≤ R.over S A + R.over T A) := by
  have h₁ := R.union_le S T
  have h₂ := R.over_univ S
  have h₃ := R.over_univ T
  exact ⟨by omega,by omega,fun A ↦ ((R.over S).max A).trans (by omega),
    fun A ↦ ((R.over T).max A).trans (by omega),split_sum (by omega)⟩

theorem lift_two [Finite α] (hn : R univ = 4) (he : R.Base E) (hx : R.Base X) :
    ∃ a x : Fin 4 → α, range a = E ∧ range x = X ∧
      (∀ j, R {a j,x j} = 2) ∧ Compatible R (fun j ↦ R.over {a j,x j}) := by
  obtain ⟨a,b,c,d,_,_,_,_,_,_,rfl⟩ := ncard_eq_four.mp ((R.base_ncard he).trans hn)
  have h₀ : R ({a,b} ∪ {c,d}) = 4 := by
    rw [insert_union,singleton_union]
    exact he.1.trans hn
  obtain ⟨hab,hcd,h₁,h₂,h₃⟩ := split_line hn h₀ (R.pair _ _) (R.pair _ _)
  obtain ⟨x,y,z,w,hx',hxy,hzw⟩ := split_four ((R.base_ncard hx).trans hn) h₁ h₂
    (fun A ha ↦ (R.subrank hx.2 ha).ge.trans (h₃ A))
  have hl : R ({a,x} ∪ {b,y}) = 4 := by
    have h := R.over_add {a,b} {x,y}
    rw [hxy,hab,insert_union,singleton_union] at h
    rw [insert_union,singleton_union,insert_comm x b]
    exact h.symm
  have hr : R ({c,z} ∪ {d,w}) = 4 := by
    have h := R.over_add {c,d} {z,w}
    rw [hzw,hcd,insert_union,singleton_union] at h
    rw [insert_union,singleton_union,insert_comm z d]
    exact h.symm
  obtain ⟨h₀,h₁,p₀,p₁,hfst⟩ := split_line hn hl (R.pair _ _) (R.pair _ _)
  obtain ⟨h₂,h₃,p₂,p₃,hsnd⟩ := split_line hn hr (R.pair _ _) (R.pair _ _)
  refine ⟨![a,b,c,d],![x,y,z,w],range_four _ _ _ _,(range_four _ _ _ _).trans hx'.symm,
      ?_,?_,hfst,hsnd,fun _ ↦ over_increment R _⟩
  · intro j
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    exact h₃
  intro j
  fin_cases j
  · exact p₀
  · exact p₁
  · exact p₂
  exact p₃

end Rota.FourSlots
