import Arithmetic.Bases.Packing.RotaCoreUsable

/-! A restricted path may displace only ordinary labels. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular Path Partial

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : Matroid α} {c b a : α → ι} {n d t u : ℕ} {F T W : Set α} {E I : Set ι}
    {x f : α}

lemma advance {R : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)} {e : α → ℕ} (h : Input M c n) (p : Prefix M c b E I n)
    (hb : ∀ j, M.IsBase (fiber b j)) (hw : W ⊆ T)
    (hc : Copies M (cohort c E) T n d) (hf : f ∉ cohort c E)
    (ht : ∀ i, (part T c i).ncard ≤ t) (hu : ∀ j, (part T b j).ncard ≤ u)
    (hpos : 0 < t) (hk : 2*t+(2*u+d+1) ≤ (E ∪ I)ᶜ.ncard)
    (hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag W c y = tag W c f)
    (S : Search (tag W c) (name b) f (jump M (cohort c E) b f) R e P U)
    (C : Funded n d T (cohort c E) b f R U) :
    ∃ (σ : Equiv.Perm α) (e : α → ℕ), Improvement (tag W c) (name b) f
      (jump M (cohort c E) b f) (circuitEnd M (name b) f) σ e := by
  obtain ⟨x,j,hx,hout,hfree,hp⟩ := usable h p hb hw S.root (ordinary hf S)
    ht hu hpos hk S.ledger C
  obtain ⟨σ,e',w,v⟩ := S.reach x hx
  have hnew : Sum.inl j ∉ e' (tag W c x) := fun hj ↦ hp (v.ended hj)
  by_cases hcl : x ∈ M.closure (shortCol b f j)
  · have hm : x ∉ shortCol b f j := fun h ↦
      hout (M.subset_closure _ (fun z _ ↦ all_ground hb z) (.inr ⟨⟨hx,h.1⟩,h.2⟩))
    obtain ⟨y,hy,hcy,hys⟩ := find_outside_circuit (shortCol_indep hb f j) hcl hm hout
    have hyr : y ∉ R := fun h ↦ hys (.inr ⟨⟨h,hy.1⟩,hy.2⟩)
    have hstep : circuitStep M b f x y := by
      unfold circuitStep
      rw [hy.2]
      exact ⟨hcl,hm,hcy⟩
    have hchild : ∃ y ∉ R, y ≠ f ∧ name b y = .inl j ∧ jump M (cohort c E) b f x y :=
      ⟨y,hyr,hy.1,name_eq.mpr hy.2,step_name.mpr hstep,fun h ↦ hys (.inl ⟨h,hy.2⟩)⟩
    obtain ⟨R',e'',P',hlt,hRS,hmarked,S'⟩ := S.grow_with_children hx w v hfree hnew hchild
    have C' := C.advance (c := c) hc hb hw hRS hout hchild hmarked
    exact advance h p hb hw hc hf ht hu hpos hk hdup S' C'
  · have hj : j = b f := by
      by_contra hn
      rw [shortCol_eq_of_ne hn, (hb j).closure_eq] at hcl
      exact hcl (all_ground hb x)
    subst j
    exact ⟨σ,e,w.finish hdup hfree hnew (end_name.mpr hcl)⟩
termination_by Fintype.card α - R.card
decreasing_by
  have := R'.card_le_univ
  omega

omit [Fintype ι] in
lemma convert_path {σ : Equiv.Perm α} {e : α → ℕ}
    (h : Improvement (tag W c) (name b) f
      (jump M F b f) (circuitEnd M (name b) f) σ e) (hf : f ∉ F) :
    Improvement (tag W c) (name b) f (circuitStep M (name b) f)
      (circuitEnd M (name b) f) σ e ∧ ∀ x ∈ F, σ x = x := by
  refine ⟨⟨h.root,h.absent,h.distinct,h.terminal,
    fun x hx hxf ↦ (h.step x hx hxf).1,?_,h.gain⟩,?_⟩
  · intro x y hx hy hxf hyf he hs
    exact h.triangular x y hx hy hxf hyf he ⟨hs,(h.step y hy hyf).2⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := σ.surjective x
    by_contra hn
    exact (h.step y (fun he ↦ hn (congrArg σ he)) (fun he ↦ hf (he ▸ hx))).2 hx

omit [Fintype ι] in
lemma preserve_sorted {σ : Equiv.Perm α} {e : α → ℕ}
    (h : Improvement (tag W c) (name b) f (circuitStep M (name b) f)
      (circuitEnd M (name b) f) σ e)
    (hs : Sorted (W \ {f}) c b) : Sorted W c (b ∘ σ) := by
  intro x hx y hy he hc
  have he' : name b (σ x) = name b (σ y) := congrArg Sum.inl he
  have hc' : tag W c x = tag W c y := by simp [tag,hx,hy,hc]
  by_cases h₁ : σ x = x
  · rw [h₁] at he'
    have hxf : x ≠ f := by rintro rfl; exact h.root h₁
    by_cases h₂ : σ y = y
    · rw [h₂] at he'
      have hyf : y ≠ f := by rintro rfl; exact h.root h₂
      exact hs x ⟨hx,hxf⟩ y ⟨hy,hyf⟩ (Sum.inl.inj he') hc
    exact (h.absent y h₂ x hxf he' hc').elim
  by_cases h₂ : σ y = y
  · rw [h₂] at he'
    have hyf : y ≠ f := by rintro rfl; exact h.root h₂
    exact (h.absent x h₁ y hyf he'.symm hc'.symm).elim
  exact h.distinct x y h₁ h₂ he' hc'

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
lemma Prefix.transfer (p : Prefix M c b E I n) (h : Given M c b (cohort c E) W a) :
    Prefix M c a E I n := by
  refine ⟨?_,fun j ↦ (h.eq j).symm ▸ p.size j,fun j ↦ (h.eq j).symm ▸ p.indep j,?_⟩
  · intro x hx y hy he hc
    exact p.sorted x hx y hy ((h.2.2 x hx).symm.trans (he.trans (h.2.2 y hy))) hc
  · intro X
    simp_rw [h.eq]
    exact p.capacity X

end Rota.Concentrated
