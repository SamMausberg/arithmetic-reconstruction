import Arithmetic.Bases.RankFour.JunoNormalize

/-! Simultaneous choices of row order and changes of row indices. -/

noncomputable section
open Set
namespace Rota.Juno.Logic
open Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {N : I → Rank α}
  {g : Grid α} {S : I → Set α}

lemma bij_equiv (e : Equiv.Perm I) : BijOn e univ univ := by
  refine ⟨fun _ _ ↦ mem_univ _, e.injective.injOn, ?_⟩
  intro i _
  exact ⟨e.symm i, mem_univ _, e.apply_symm_apply _⟩

lemma choose_grid (ht : ∀ i, (S i).ncard = 3) (hr : ∀ i, R (S i) = 2) :
    ∃ g : Grid α, (∀ i, BijOn (g i) univ (S i)) ∧ (∀ i, Ordered R (g i)) ∧
      (∀ i, i ≠ 0 → R {g i 0,g i 2} = 2 → Compatible R (g 0) (g i)) := by
  obtain ⟨f,hf,ho⟩ := order_row (ht 0) (hr 0)
  have h : ∀ i, ∃ t : I → α, BijOn t univ (S i) ∧ Ordered R t ∧
      (i = 0 → t = f) ∧ (i ≠ 0 → R {t 0,t 2} = 2 → Compatible R f t) := by
    intro i
    by_cases hi : i = 0
    · subst i
      exact ⟨f,hf,ho,fun _ ↦ rfl,fun hn ↦ (hn rfl).elim⟩
    obtain ⟨t,ht',ho'⟩ := order_row (ht i) (hr i)
    by_cases he : R {t 0,t 2} = 2
    · obtain ⟨e,he'⟩ := order_match ho (ho'.full he)
      exact ⟨_,ht'.comp (bij_equiv e),((ho'.full he).comp e).ord,
        fun he ↦ (hi he).elim,fun _ _ ↦ he'⟩
    · exact ⟨t,ht',ho',fun he ↦ (hi he).elim,fun _ ht ↦ (he ht).elim⟩
  choose g hg using h
  refine ⟨g,fun i ↦ (hg i).1,fun i ↦ (hg i).2.1,?_⟩
  intro i hi h₂
  rw [(hg 0).2.2.1 rfl]
  exact (hg i).2.2.2 hi h₂

lemma nonzero_row (r : Nat) : f3 (1+r%2) ≠ 0 := by
  intro h
  have hh := congrArg Fin.val h
  change (1+r%2)%3 = 0 at hh
  omega

lemma diff_step (i j : Nat) : f3 (i%2) ≠ f3 (i%2 + 1 + j%2) := by
  intro h
  have hh := congrArg Fin.val h
  simp only [f3] at hh
  omega

lemma nonlast (i : Nat) : f3 (i%2) ≠ 2 := by
  intro h
  have hh := congrArg Fin.val h
  change (i%2)%3 = 2 at hh
  omega

omit [Finite α] in
lemma grid_normal (N : I → Rank α) (ho : ∀ i, Ordered R (g i))
    (hc : ∀ i, i ≠ 0 → R {g i 0,g i 2} = 2 → Compatible R (g 0) (g i)) :
    Normal (val R N g) where
  start r := by rw [val_row]; exact (ho _).start
  order r := by rw [val_good,val_row]; exact (ho _).last
  first r i j := by
    rw [val_good,val_q,lab_cell,lab_cell]
    intro h
    exact hc _ (nonzero_row r) h _ (Or.inl (nonlast i)) _ (diff_step i j)
  last r j := by
    rw [val_good,val_good,val_q,lab_cell,lab_cell]
    intro h₀ h
    exact hc _ (nonzero_row r) h 2 (Or.inr h₀) _ (Ne.symm (nonlast j))

omit [Finite α] in
lemma no_relabel (hb : ¬ Rainbow3 N S) (e : Equiv.Perm I) :
    ¬ Rainbow3 (N ∘ e) (S ∘ e) := by
  rintro ⟨f,hf,hn⟩
  apply hb
  refine ⟨fun i j ↦ f (e.symm i) (e.symm j),?_,?_⟩
  · intro i
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using
      (hf (e.symm i)).comp (bij_equiv e.symm)
  · intro j
    have he := e.symm.surjective.range_comp (fun i ↦ f i (e.symm j))
    simp only [Function.comp_def] at he
    simpa only [Function.comp_def,he,Equiv.apply_symm_apply] using hn (e.symm j)

end Rota.Juno.Logic
