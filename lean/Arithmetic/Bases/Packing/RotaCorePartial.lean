import Arithmetic.Bases.Packing.RotaCoreSearch

/-! Partial rainbow packing relative to a capacitated frozen prefix. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular Path Partial

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b a : α → ι} {n d t : ℕ} {T W : Set α} {E I : Set ι}
    {f : α}

omit [Fintype α] [Fintype ι] in
lemma duplicate (ha : Sorted (W \ {f}) c a) (hn : ¬ Sorted W c a) :
    ∃ y, y ≠ f ∧ name a y = name a f ∧ tag W c y = tag W c f := by
  unfold Sorted at hn
  push_neg at hn
  obtain ⟨x,hx,y,hy,he,hc,hne⟩ := hn
  by_cases hxf : x = f
  · subst x
    exact ⟨y,hne.symm,congrArg Sum.inl he.symm,by simp [tag,hx,hy,hc]⟩
  by_cases hyf : y = f
  · subst y
    exact ⟨x,hne,congrArg Sum.inl he,by simp [tag,hx,hy,hc]⟩
  exact (hne (ha x ⟨hx,hxf⟩ y ⟨hy,hyf⟩ he hc)).elim

/-- A new point can be declared designated without disturbing the
frozen entries, even if some other copies are still left untagged. -/
lemma add_one (h : Input M c n) (p : Prefix M c b E I n)
    (hc : Copies M (cohort c E) T n d) (ht : ∀ i, (part T c i).ncard ≤ t)
    (hFT : Disjoint (cohort c E) T) (hpos : 0 < t)
    (hk : 2*t + (2*(2*t+E.ncard+1)+d+1) ≤ (E ∪ I)ᶜ.ncard)
    (hw : W ⊆ T) (hf : f ∈ W)
    (hprev : ∃ a, Given M c b (cohort c E) (W \ {f}) a) :
    ∃ a, Given M c b (cohort c E) W a := by
  obtain ⟨a,ha,hu⟩ := rebalance hFT (fun j ↦ (p.size j).le) (diff_subset.trans hw) ht hprev
  by_cases hs : Sorted W c a
  · exact ⟨a,ha.1,hs,ha.2.2⟩
  have hf' : f ∉ cohort c E := fun hh ↦ disjoint_left.mp hFT hh (hw hf)
  obtain ⟨σ,e,imp⟩ := advance h (p.transfer ha) ha.1 hw hc hf' ht hu hpos hk
    (duplicate ha.2.1 hs) (Path.initial _ _ _ _) (empty_funds _ _ _ _ _ _)
  obtain ⟨im,fix⟩ := convert_path imp hf'
  refine ⟨a ∘ σ,?_,preserve_sorted im ha.2.1,?_⟩
  · intro j
    have hj : M.IsBase (fiber (name a) (.inl j)) := by simpa using ha.1 j
    have hu := improve_isBase_at (all_ground ha.1) im (.inl j) hj
    change M.IsBase (fiber (name (a ∘ σ)) (.inl j)) at hu
    simpa using hu
  · intro x hx
    exact (congrArg a (fix x hx)).trans (ha.2.2 x hx)

theorem frozen_packing [Nonempty ι] (h : Input M c n) (p : Prefix M c b E I n)
    (hc : Copies M (cohort c E) T n d) (ht : ∀ i, (part T c i).ncard ≤ t)
    (hFT : Disjoint (cohort c E) T) (hpos : 0 < t)
    (hk : 2*t + (2*(2*t+E.ncard+1)+d+1) ≤ (E ∪ I)ᶜ.ncard) :
    ∃ a : α → ι, (∀ j, M.IsBase (fiber a j)) ∧ Sorted T c a ∧
      Sorted (cohort c E) c a ∧ ∀ j, (part T a j).ncard ≤ 2*t+E.ncard+1 := by
  have aux (W : Set α) (hw : W ⊆ T) : ∃ a, Given M c b (cohort c E) W a := by
    induction W, Set.toFinite W using Set.Finite.induction_on with
    | empty =>
      obtain ⟨a,ha,hf⟩ := p.extend h
      exact ⟨a,ha,fun _ hx ↦ hx.elim,hf⟩
    | @insert f W hf _ ih =>
      apply add_one h p hc ht hFT hpos hk hw (mem_insert f W)
      rw [Set.insert_diff_self_of_notMem hf]
      exact ih ((Set.subset_insert f W).trans hw)
  obtain ⟨a,ha,hu⟩ := rebalance hFT (fun j ↦ (p.size j).le) Set.Subset.rfl ht
    (aux T Set.Subset.rfl)
  exact ⟨a,ha.1,ha.2.1,(p.transfer ha).sorted,hu⟩

end Rota.Concentrated
