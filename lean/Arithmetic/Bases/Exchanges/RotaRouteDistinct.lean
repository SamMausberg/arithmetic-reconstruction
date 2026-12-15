import Arithmetic.Bases.Exchanges.RotaRouteChoices

/-!
# Strictly increasing the number of distinct points

When the first replacement is itself a duplicate, a second swap
removes its original occurrence and keeps the new one.
-/
noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {W : Set α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

variable [Fintype ι]

def diversity (p : α → β) (X : ι → ι → α) := ∑ l, (seen p X l).ncard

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

private lemma two (hr : r ≠ i) (he : p (X r l) = p (X i l))
    (hm : m ≠ l) (ha : a ≠ l) (ha' : a ≠ m) (hs : s ≠ i)
    (ho : p (X i l) ∉ seen p X m)
    (hw : p (X i m) = p (X s l)) (hn : p (X s a) ∉ seen p X l)
    (hv : p (X s l) ∉ seen p X a) :
    diversity p X < diversity p (turn (turn X i l m) s l a) := by
  let Y := turn (turn X i l m) s l a
  have hl : (seen p X l).ncard < (seen p Y l).ncard := by
    have hn' : p (Y s l) ∉ seen p X l := by
      unfold Y
      rw [turn_left,turn_row hs]
      exact hn
    apply strict _ hn'
    rintro _ ⟨k,rfl⟩
    by_cases hk : k = i
    · subst k
      have hrs : r ≠ s := by
        rintro rfl
        exact ho ⟨i,hw.trans he⟩
      refine ⟨r,?_⟩
      dsimp only [Y]
      rw [turn_row hrs,turn_row hr]
      exact he
    by_cases hk' : k = s
    · subst k
      refine ⟨i,?_⟩
      dsimp only [Y]
      rw [turn_row hs.symm,turn_left]
      exact hw
    exact ⟨k,congrArg p ((turn_row hk').trans (turn_row hk))⟩
  refine Finset.sum_lt_sum ?_ ⟨l,Finset.mem_univ _,hl⟩
  intro b _
  by_cases h₁ : b = l
  · subst b; exact hl.le
  by_cases h₂ : b = m
  · subst b
    apply kept (i:=i) (fun _ hk => (turn_other hm ha'.symm).trans (turn_row hk))
    rw [turn_other hm ha'.symm,turn_right]
    exact ho
  by_cases h₃ : b = a
  · subst b
    apply kept (i:=s) (fun _ hk => (turn_row hk).trans (turn_other ha ha'))
    rw [turn_right,turn_row hs]
    exact hv
  rw [seen_eq,seen_eq,turn_col h₁ h₃,turn_col h₁ h₂]

variable [Fintype α]

lemma Data.raise_diversity (h : Data M c p P n d μ W) (hX : Layout c X)
    (hr : r ≠ i) (he : p (X r l) = p (X i l)) (hp : ¬ P i l) :
    ∃ Z, Layout c Z ∧ fixes X P Z ∧ diversity p X < diversity p Z := by
  obtain ⟨U,f,V,hc⟩ := h.choices hX l i l
  obtain ⟨m,hm⟩ := (Set.ncard_pos (Set.toFinite U)).mp (by have := h.large; have := hc.many; omega)
  obtain ⟨a,ha⟩ := (Set.ncard_pos (Set.toFinite (V m))).mp
    (by have := h.large; have := hc.many' m hm; omega)
  obtain ⟨hfree,hout,hroute⟩ := hc.choice m hm a ha
  have hfix : fixes X P (turn X i l m) := turn_fixes (fun _ _ _ => rfl) hp hfree
  rcases hroute with hin | ⟨hs,h₁,h₂,hw,hn,hv⟩
  · exact ⟨_,turn_layout hX i l m,hfix,one hr he hout hin⟩
  obtain ⟨ha',_,ha''⟩ := hc.other' m hm a ha
  exact ⟨_,turn_layout (turn_layout hX i l m) _ _ _,turn_fixes hfix h₁ h₂,
    two hr he (hc.other _ hm).1 ha' ha'' hs hout hw hn hv⟩

end Rota.Girth.Route
