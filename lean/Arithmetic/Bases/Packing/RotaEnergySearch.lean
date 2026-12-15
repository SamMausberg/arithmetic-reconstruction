import Arithmetic.Bases.Packing.RotaEnergyPalette

/-!
# An unsuccessful search forces a split

This specializes the search from RotaPartialCount and RotaPartial.
A rectangle of blocked source rows and columns would nearly saturate
the palette incidence bound, contrary to the codegree choice.
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Matroid Finset Path Partial
variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : Matroid α} {T : Set α} {c b : α → ι} {f x : α} {R : Finset α}
    {P U : ι ⊕ α → Finset (ι ⊕ α)} {r : ℕ} {I J : Finset ι}

lemma no_rectangle (L : Ledger (tag T c) (name b) f R P U)
    (C : Credit M T b f R U) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3 + r/200)
    (hopt : SpreadOut (T \ {f}) c b r)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hrect : Fintype.card ι < I.card + J.card)
    (H : Blocked T c b f P I J)
    (hn : ∀ i ∈ I, 0 < (row (tag T c) R (.inl i)).card)
    (hs : ∀ j ∈ J, M.eRk (trace M T b f R j) + 1 ≤ r) : False := by
  by_cases hw' : 4*r ≤ Fintype.card ι + 3
  · exact rectangle_contradiction L C hc hb hr hI hJ (by omega) H hn hs
  let V := palettes (T \ {f}) c b
  have hbnd : Bounded V r :=
    bounded hc hb ((M.eRk_mono Set.diff_subset).trans hr)
  have hlow (j : ι) (hj : j ∈ J) : #I + 1 ≤ r + #(V j ∩ I) := by
    have hpaid : (paid (U (.inl j))).card + 1 ≤ r := by
      exact_mod_cast (add_le_add_right (C j) 1).trans (hs j hj)
    have hsub : I.image (Sum.inl : ι → ι ⊕ α) ⊆
        paid (U (.inl j)) ∪ (V j ∩ I).image Sum.inl := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rcases H i hi j hj with hp | ⟨y,hy,hyj,ht,he⟩
      · exact mem_union_left _ (mem_paid.mpr (L.paid _ _ hp))
      exact mem_union_right _ (mem_image.mpr ⟨i,
        mem_inter.mpr ⟨mem_colors.mpr ⟨y,⟨⟨ht,hy⟩,hyj⟩,he⟩,hi⟩,rfl⟩)
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inl_injective] at hu
    omega
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  have h₁ := hlow j hj
  have h₂ := (card_le_card (show V j ∩ I ⊆ V j from inter_subset_left)).trans (hbnd.col j)
  have h₃ := row_bound L hc hr H hi
  have h₄ : (row (tag T c) R (.inl i)).card ≤ r :=
    (card_le_card (filter_subset_filter _ (subset_univ R))).trans (tag_size hc hr i)
  apply hopt I J
  refine ⟨hbnd,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [card_compl]
    omega
  · intro k hk
    have hu := hlow k hk
    change 199*r ≤ 200*#(V k ∩ I)
    omega
  intro k hk
  have hu := hlow k hk
  have hv := hbnd.col k
  have he := card_inter_add_card_sdiff (V k) I
  change 200*#(V k \ I) ≤ r
  omega

lemma available (L : Ledger (tag T c) (name b) f R P U) (C : Credit M T b f R U)
    (hf : f ∈ R) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3 + r/200)
    (hopt : SpreadOut (T \ {f}) c b r) :
    ∃ (x : α) (j : ι), x ∈ R ∧ x ∉ M.closure (col b f R j : Set α) ∧
      Absent (tag T c) (name b) f (tag T c x) (.inl j) ∧
      Sum.inl j ∉ P (tag T c x) := by
  have hrows (i : ι) : (row c R i).card ≤ R.card := card_le_card (filter_subset _ _)
  have hcols (j : ι) : (col b f R j).card ≤ R.card := card_le_card (filter_subset _ _)
  obtain ⟨k,_,hrect⟩ := rectangle _ _ R.card hrows hcols (imbalance c b hf)
  let I := univ.filter fun i ↦ k < (row c R i).card
  let J := univ.filter fun j ↦ (col b f R j).card ≤ k
  change Fintype.card ι < I.card + J.card at hrect
  have hI : I.Nonempty := card_pos.mp (by have := J.card_le_univ; omega)
  have hJ : J.Nonempty := card_pos.mp (by have := I.card_le_univ; omega)
  by_contra hstall
  have hpair (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ J) :
      (Sum.inl j ∈ P (.inl i) ∨ ∃ y, y ≠ f ∧ b y = j ∧ y ∈ T ∧ c y = i) ∧
      M.eRk (trace M T b f R j) + 1 ≤ r ∧ 0 < (row (tag T c) R (.inl i)).card := by
    have h₁ : M.Indep (col b f R j : Set α) :=
      (hb j).indep.subset fun _ h ↦ (mem_filter.mp h).2.2
    have h₂ : M.Indep (row c R i : Set α) :=
      (hc i).indep.subset fun _ h ↦ (mem_filter.mp h).2
    have hlt := lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hi).2
    obtain ⟨x,hx,hout⟩ := independent_escapes h₁ h₂ hlt
    obtain ⟨hxR,hxi⟩ := mem_filter.mp hx
    have ht : x ∈ T := by
      by_contra ht
      exact hstall ⟨x,j,hxR,hout,private_free L hb hxR ht hout⟩
    refine ⟨?_,trace_lt hr (all_ground hb x) ht hout,card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxR,tag_left.mpr ⟨ht,hxi⟩⟩⟩⟩
    by_cases hp : Sum.inl j ∈ P (.inl i)
    · exact Or.inl hp
    right
    by_contra hn
    apply hstall
    refine ⟨x,j,hxR,hout,?_⟩
    rw [tag_left.mpr ⟨ht,hxi⟩]
    exact ⟨fun y hy hyj htag ↦ hn ⟨y,hy,name_eq.mp hyj,tag_left.mp htag⟩,hp⟩
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  exact no_rectangle L C hc hb hr hw hopt ⟨i,hi⟩ ⟨j,hj⟩ hrect
    (fun i hi j hj ↦ (hpair i hi j hj).1) (fun i hi ↦ (hpair i hi j hj).2.2)
    (fun j hj ↦ (hpair i hi j hj).2.1)

lemma search {R : Finset α} {d : α → ℕ} {P U : ι ⊕ α → Finset (ι ⊕ α)}
    (S : Search (tag T c) (name b) f (circuitStep M (name b) f) R d P U)
    (C : Credit M T b f R U) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3 + r/200)
    (hopt : SpreadOut (T \ {f}) c b r)
    (hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag T c y = tag T c f) :
    ∃ (σ : Equiv.Perm α) (d : α → ℕ), Improvement (tag T c) (name b) f
      (circuitStep M (name b) f) (circuitEnd M (name b) f) σ d := by
  obtain ⟨x,j,hx,hout,hfree,hp⟩ := available S.ledger C S.root hc hb hr hw hopt
  obtain ⟨σ,e,w,v⟩ := S.reach x hx
  have hnew : Sum.inl j ∉ e (tag T c x) := fun hj ↦ hp (v.ended hj)
  by_cases hcl : x ∈ M.closure (shortCol b f j)
  · have hm : x ∉ shortCol b f j := fun h ↦
      hout (M.subset_closure _ (fun z _ ↦ all_ground hb z) (mem_filter.mpr ⟨hx,h⟩))
    obtain ⟨y,hy,hcy,hys⟩ := find_outside_circuit (shortCol_indep hb f j) hcl hm hout
    have hyr : y ∉ R := fun h ↦ hys (mem_filter.mpr ⟨h, hy⟩)
    have hstep : circuitStep M b f x y := by
      unfold circuitStep
      rw [hy.2]
      exact ⟨hcl,hm,hcy⟩
    obtain ⟨R',d',P',hlt,hRS,hmarked,S'⟩ := S.grow_with_children hx w v hfree hnew
      ⟨y,hyr,hy.1,name_eq.mpr hy.2,step_name.mpr hstep⟩
    have C' := C.advance (c := c) hb hRS hout ⟨y,hyr,hy.1,hy.2,hstep⟩ hmarked
    exact search S' C' hc hb hr hw hopt hdup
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

end Rota.Energy
