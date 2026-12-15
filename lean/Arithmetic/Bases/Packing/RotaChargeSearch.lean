import Arithmetic.Bases.Packing.RotaChargeAdvance

/-! At a stalled search the row and column bounds are incompatible. -/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


variable {q : ℕ}

lemma column_coverage (L : Ledger (tag T c) (name b) f R P U)
    (C : Control M T b f R U t n) (hcol : ∀ i, (cells T b i).ncard ≤ v)
    {I : Finset ι} {j : ι} (hc : ∀ i ∈ I, j ∈ locks T c b P i) :
    I.card ≤ n j + v := by
  let D := (cells T b j).toFinset
  have hsub : I.image (Sum.inl : ι → ι ⊕ α) ⊆ paid (U (.inl j)) ∪ D.image (tag T c) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rcases (mem_filter.mp (hc i hi)).2 with hp|⟨y,ht,hc',hb⟩
    · exact mem_union_left _ (mem_paid.mpr (L.paid _ _ hp))
    exact mem_union_right _ (mem_image.mpr ⟨y,Set.mem_toFinset.mpr ⟨ht,hb⟩,tag_left.mpr ⟨ht,hc'⟩⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective] at hu
  have hd : D.card ≤ v := by
    unfold D
    rw [← Set.ncard_eq_toFinset_card']
    exact hcol _
  exact hu.trans (Nat.add_le_add (C.charges j) (card_image_le.trans hd))

lemma select_step (L : Ledger (tag T c) (name b) f R P U)
    (C : Control M T b f R U t n) (hf : f ∈ R)
    (hc : ∀ i, M.IsBase (fiber c i)) (hb : ∀ i, M.IsBase (fiber b i))
    (hrow : ∀ i, (cells T c i).ncard ≤ t) (hcol : ∀ i, (cells T b i).ncard ≤ v)
    (hw : Range M T (Fintype.card ι) t v q) :
    ∃ x j, Chosen M T c b f R P n x j := by
  apply choose L hb n
  have hrows (i : ι) : (row c R i).card ≤ R.card := card_le_card (filter_subset _ _)
  have hcols (j : ι) : (col b f R j).card ≤ R.card := card_le_card (filter_subset _ _)
  obtain ⟨k,_,hrect⟩ := rectangle _ _ R.card hrows hcols (imbalance c b hf)
  let I := univ.filter fun i ↦ k < (row c R i).card
  let J := univ.filter fun j ↦ (col b f R j).card ≤ k
  change Fintype.card ι < I.card + J.card at hrect
  have hI : I.Nonempty := card_pos.mp (by have := J.card_le_univ; omega)
  have hJ : J.Nonempty := card_pos.mp (by have := I.card_le_univ; omega)
  by_contra hstall
  have hpair (i : ι) (hi : i ∈ I) : J ⊆ locks T c b P i := by
    intro j hj
    have h₁ : M.Indep (col b f R j : Set α) :=
      (hb j).indep.subset fun _ h ↦ (mem_filter.mp h).2.2
    have h₂ : M.Indep (row c R i : Set α) :=
      (hc i).indep.subset fun _ h ↦ (mem_filter.mp h).2
    have hlt := lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hi).2
    obtain ⟨x,hx,hout⟩ := independent_escapes h₁ h₂ hlt
    obtain ⟨hxR,hxi⟩ := mem_filter.mp hx
    have ht : x ∈ T := by
      by_contra ht
      exact hstall ⟨x,hxR,j,hout,private_free L hb hxR ht hout⟩
    by_contra hn
    apply hstall
    refine ⟨x,hxR,j,hout,?_⟩
    rw [tag_left.mpr ⟨ht,hxi⟩]
    refine ⟨fun y _ hyb htag => ?_,fun hp => hn (mem_filter.mpr ⟨mem_univ _,Or.inl hp⟩)⟩
    exact hn (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨y,(tag_left.mp htag).1,
      (tag_left.mp htag).2,name_eq.mp hyb⟩⟩)
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  have hJ' := (card_le_card (hpair _ hi)).trans (locks_bound L hrow i)
  have hI' := column_coverage L C hcol (I := I) (j := j) (fun i hi => hpair _ hi hj)
  have := C.bound hw j
  have := hw.enough
  omega

lemma complete {R : Finset α} {d : α → ℕ} {P U : ι ⊕ α → Finset (ι ⊕ α)}
    {n : ι → ℕ} (S : Search (tag T c) (name b) f (circuitStep M (name b) f) R d P U)
    (C : Control M T b f R U t n)
    (hc : ∀ i, M.IsBase (fiber c i)) (hb : ∀ i, M.IsBase (fiber b i))
    (hrow : ∀ i, (cells T c i).ncard ≤ t) (hcol : ∀ i, (cells T b i).ncard ≤ v)
    (hw : Range M T (Fintype.card ι) t v q)
    (hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag T c y = tag T c f) :
    ∃ (σ : Equiv.Perm α) (d : α → ℕ), Improvement (tag T c) (name b) f
      (circuitStep M (name b) f) (circuitEnd M (name b) f) σ d := by
  obtain ⟨x,j,h⟩ := select_step S.ledger C S.root hc hb hrow hcol hw
  have hx := h.mem
  obtain ⟨hout,hfree,hp⟩ := h.legal
  obtain ⟨σ,e,w,v₀⟩ := S.reach x hx
  have hnew : Sum.inl j ∉ e (tag T c x) := fun hj ↦ hp (v₀.ended hj)
  by_cases hcl : x ∈ M.closure (shortCol b f j)
  · have hm : x ∉ shortCol b f j := fun h' ↦
      hout (M.subset_closure _ (fun z _ ↦ all_ground hb z) (mem_filter.mpr ⟨hx,h'⟩))
    obtain ⟨y,hy,hcy,hys⟩ := find_outside_circuit (shortCol_indep hb f j) hcl hm hout
    have hyr : y ∉ R := fun h' ↦ hys (mem_filter.mpr ⟨h', hy⟩)
    have hstep : circuitStep M b f x y := by
      unfold circuitStep
      rw [hy.2]
      exact ⟨hcl,hm,hcy⟩
    obtain ⟨R',d',P',hlt,hRS,hmarked,S'⟩ := S.grow_with_children hx w v₀ hfree hnew
      ⟨y,hyr,hy.1,name_eq.mpr hy.2,step_name.mpr hstep⟩
    have hnew' := incoming_closed hb ⟨y,hyr,hy.1,hy.2,hstep⟩ hmarked
    obtain ⟨n',C'⟩ := C.advance S.ledger hrow hb h hRS hnew'
    exact complete S' C' hc hb hrow hcol hw hdup
  · have hj : j = b f := by
      by_contra hn
      rw [shortCol_eq_of_ne hn, (hb j).closure_eq] at hcl
      exact hcl (all_ground hb x)
    subst j
    exact ⟨σ,d,w.finish hdup hfree hnew (end_name.mpr hcl)⟩
termination_by Fintype.card α - R.card
decreasing_by
  have := R'.card_le_univ
  omega

end Rota.Charge
