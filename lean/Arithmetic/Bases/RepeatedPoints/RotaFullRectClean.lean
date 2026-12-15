import Arithmetic.Bases.RepeatedPoints.RotaFullRectDonors

/-! Cleaning a completion without disturbing the fixed part. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

section

omit [Fintype α]

private lemma kept (h : ∀ k, k ≠ i → Y k l = X k l) (hn : p (Y i l) ∉ seen p X l) :
    (seen p X l).ncard ≤ (seen p Y l).ncard := by
  have hf : (seen p Y l).Finite := Set.finite_range _
  have hs : insert (p (Y i l)) (seen p X l) ⊆ insert (p (X i l)) (seen p Y l) := by
    rintro _ (rfl | ⟨k,rfl⟩)
    · exact Or.inr (in_seen _ _ _ _)
    by_cases hk : k = i
    · subst k
      exact Or.inl rfl
    exact Or.inr ⟨k,congrArg p (h k hk)⟩
  have hu := (Set.ncard_le_ncard hs (hf.insert _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_insert_of_notMem hn (Set.finite_range _)] at hu
  exact Nat.le_of_succ_le_succ hu

private lemma strict (h : seen p X l ⊆ seen p Y l) (hn : p (Y i l) ∉ seen p X l) :
    (seen p X l).ncard < (seen p Y l).ncard :=
  Set.ncard_lt_ncard ⟨h,fun hs => hn (hs (in_seen _ _ _ _))⟩ (Set.finite_range _)

private lemma one (hr : r ≠ i) (he : p (X r l) = p (X i l))
    (ho : p (X i l) ∉ seen p X m) (hn : p (X i m) ∉ seen p X l) :
    diversity p X < diversity p (turn X i l m) := by
  let Y := turn X i l m
  have hl : (seen p X l).ncard < (seen p Y l).ncard := by
    apply strict (i:=i) _ (by rw [show Y i l = X i m from turn_left _ _ _ _]; exact hn)
    rintro _ ⟨k,rfl⟩
    by_cases hk : k = i
    · subst k
      exact ⟨r,(congrArg p (turn_row hr)).trans he⟩
    exact ⟨k,congrArg p (turn_row hk)⟩
  refine Finset.sum_lt_sum ?_ ⟨l,Finset.mem_univ _,hl⟩
  intro b _
  by_cases h₁ : b = l
  · subst b; exact hl.le
  by_cases h₂ : b = m
  · subst b
    exact kept (i:=i) (fun _ hk => turn_row hk) (by rw [turn_right]; exact ho)
  rw [seen_eq,seen_eq,turn_col h₁ h₂]

end

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

theorem exists_clean : ∃ Y, Layout c Y ∧ Clean p Y ∧ fixes B P Y := by
  let E := Finset.univ.filter (fun Y ↦ Layout c Y ∧ fixes B P Y)
  have he : B ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.layout,fun _ _ _ ↦ rfl⟩
  obtain ⟨Y,hy,hmax⟩ := Finset.exists_max_image E (diversity p) ⟨B,he⟩
  obtain ⟨hY,hfix⟩ := (Finset.mem_filter.mp hy).2
  have forced {l i r : ι} (hr : r ≠ i) (hp : p (Y r l) = p (Y i l)) : P i l := by
    by_contra hn
    obtain ⟨hi,hl⟩ := (h.free i l).mp hn
    obtain ⟨m,hm,hd,_⟩ := (Set.ncard_pos (Set.toFinite
      {k ∈ C | donor p Y ∅ ∅ l i k ∧ donor p Y ∅ ∅ l i k})).mp
        (by have := h.donors_empty hY hfix hi hl hl; have := h.large; omega)
    have hlt := one hr hp hd.2.2.1 hd.2.2.2
    exact hlt.not_ge (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      turn_layout hY i l m,turn_fixes hfix hn ((h.free _ _).mpr ⟨hi,hm⟩)⟩))
  refine ⟨Y,hY,?_,hfix⟩
  intro l r i hp
  by_contra hr
  have h₁ := forced hr hp
  have h₂ := forced (Ne.symm hr) hp.symm
  exact hr (h.static l h₂ h₁ (by
    change p (B r l) = p (B i l)
    rw [← hfix _ _ h₁,← hfix _ _ h₂]
    exact hp))

end Room
end Rota.Girth.Rect
