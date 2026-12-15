import Arithmetic.Bases.Arrays.RotaPartialCredit

/-!
# The marked-rank rectangle

The imbalance rectangle uses the original rows, including untagged
elements. If every possible extension is blocked, every witnessing
outside element has to be tagged. Such a rectangle cannot have side
lengths with sum greater than the width.
-/
noncomputable section
open scoped Classical
namespace Rota.Partial
open Matroid Finset Path

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : Matroid α} {T : Set α} {c b : α → ι} {f x : α} {R : Finset α}
    {P U : ι ⊕ α → Finset (ι ⊕ α)} {r : ℕ} {I J : Finset ι}

omit [Fintype ι] in
lemma tag_size (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRk T ≤ r) (i : ι) :
    (row (tag T c) univ (.inl i)).card ≤ r := by
  let D := row (tag T c) univ (.inl i)
  have hm (x : α) (hx : x ∈ D) : x ∈ T ∧ c x = i :=
    tag_left.mp (mem_filter.mp hx).2
  have hi : M.Indep (D : Set α) := (hc i).indep.subset fun x hx ↦ (hm x hx).2
  have hu := (hi.encard_le_eRk_of_subset (X := T) (fun x hx ↦ (hm x hx).1)).trans hr
  rw [Set.encard_coe_eq_coe_finsetCard] at hu
  exact_mod_cast hu

omit [Fintype α] [Fintype ι] in
lemma private_free (L : Ledger (tag T c) (name b) f R P U) {j : ι}
    (hb : ∀ i, M.IsBase (fiber b i)) (hx : x ∈ R) (ht : x ∉ T)
    (hout : x ∉ M.closure (col b f R j : Set α)) :
    Absent (tag T c) (name b) f (tag T c x) (.inl j) ∧
    Sum.inl j ∉ P (tag T c x) := by
  rw [show tag T c x = .inr x from tag_right.mpr ⟨ht,rfl⟩]
  constructor
  · intro y hy hyj he
    obtain rfl := (tag_right.mp he).2
    exact hout (M.subset_closure _ (fun z _ ↦ all_ground hb z)
      (mem_filter.mpr ⟨hx, hy, name_eq.mp hyj⟩))
  have hu : (row (tag T c) R (.inr x)).card ≤ 1 := by
    refine card_le_one.mpr fun y hy z hz ↦ ?_
    exact (tag_right.mp (mem_filter.mp hy).2).2.trans
      (tag_right.mp (mem_filter.mp hz).2).2.symm
  have hv := L.rows (.inr x)
  have he : P (.inr x) = ∅ := card_eq_zero.mp (by omega)
  simp [he]

/-- Obstruction at each pair in a stalled rectangle. -/
def Blocked (T : Set α) (c b : α → ι) (f : α) (P : ι ⊕ α → Finset (ι ⊕ α))
    (I J : Finset ι) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, Sum.inl j ∈ P (.inl i) ∨
    ∃ y, y ≠ f ∧ b y = j ∧ y ∈ T ∧ c y = i

omit [Fintype ι] in
lemma row_bound (L : Ledger (tag T c) (name b) f R P U)
    (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRk T ≤ r)
    (H : Blocked T c b f P I J) {i : ι} (hi : i ∈ I) :
    J.card ≤ (row (tag T c) R (.inl i)).card - 1 + r := by
  let D := row (tag T c) univ (.inl i)
  have hsub : J.image (Sum.inl : ι → ι ⊕ α) ⊆ P (.inl i) ∪ D.image (name b) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    rcases H i hi j hj with hp | ⟨y,_,hy,ht,he⟩
    · exact mem_union_left _ hp
    · exact mem_union_right _ (mem_image.mpr ⟨y,
        mem_filter.mpr ⟨mem_univ _,tag_left.mpr ⟨ht,he⟩⟩,name_eq.mpr hy⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective] at hu
  exact hu.trans (Nat.add_le_add (L.rows _) (card_image_le.trans (tag_size hc hr _)))

omit [Fintype ι] in
lemma rectangle_contradiction (L : Ledger (tag T c) (name b) f R P U)
    (C : Credit M T b f R U) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hrect : 4*r ≤ I.card + J.card + 2)
    (H : Blocked T c b f P I J)
    (hn : ∀ i ∈ I, 0 < (row (tag T c) R (.inl i)).card)
    (hs : ∀ j ∈ J, M.eRk (trace M T b f R j) + 1 ≤ r) : False := by
  obtain ⟨j,hj⟩ := hJ
  have hpaid : (paid (U (.inl j))).card + 1 ≤ r := by
    exact_mod_cast (add_le_add_right (C j) 1).trans (hs j hj)
  let D := (col b f univ j).filter fun y ↦ y ∈ T ∧ c y ∈ I
  have hsub : I.image (Sum.inl : ι → ι ⊕ α) ⊆ paid (U (.inl j)) ∪ D.image (tag T c) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rcases H i hi j hj with hp | ⟨y,hy,hyj,ht,he⟩
    · exact mem_union_left _ (mem_paid.mpr (L.paid _ _ hp))
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hy,hyj⟩,ht,he ▸ hi⟩,tag_left.mpr ⟨ht,he⟩⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective] at hu
  have hd (x : α) (hx : x ∈ D) : (x ≠ f ∧ b x = j) ∧ x ∈ T ∧ c x ∈ I :=
    ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have hD : D.card ≤ r := by
    refine (card_le_card ?_).trans (tag_size hb hr j)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,tag_left.mpr ⟨(hd x hx).2.1,(hd x hx).1.2⟩⟩
  have hu' : (D.image (tag T c)).card ≤ D.card := card_image_le
  have full (i : ι) (hi : i ∈ I) :
      row (tag T c) R (.inl i) = row (tag T c) univ (.inl i) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ R))
    change (row (tag T c) univ (.inl i)).card ≤ (row (tag T c) R (.inl i)).card
    have hp := hn i hi
    have h := row_bound L hc hr H hi
    have h' := tag_size hc hr i
    omega
  have hmark : (D : Set α) ⊆ trace M T b f R j := by
    intro x hx
    have h := hd x hx
    have hx' : x ∈ row (tag T c) R (.inl (c x)) := by
      rw [full _ h.2.2]
      exact mem_filter.mpr ⟨mem_univ _,tag_left.mpr ⟨h.2.1,rfl⟩⟩
    exact ⟨h.2.1,M.subset_closure _ (fun y _ ↦ all_ground hb y)
      (mem_filter.mpr ⟨(mem_filter.mp hx').1,h.1⟩)⟩
  have hi : M.Indep (D : Set α) := (hb j).indep.subset fun x hx ↦ (hd x hx).1.2
  have hv : D.card + 1 ≤ r := by
    have h := (add_le_add_right (hi.encard_le_eRk_of_subset hmark) 1).trans (hs j hj)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  obtain ⟨i,hi⟩ := hI
  have hJ' := row_bound L hc hr H hi
  rw [full i hi] at hJ'
  have hc' := tag_size hc hr i
  omega

/-- A marked label can be sent to an unblocked column outside the
closure of the marked part of that column. -/
lemma usable (L : Ledger (tag T c) (name b) f R P U) (C : Credit M T b f R U)
    (hf : f ∈ R) (hc : ∀ i, M.IsBase (fiber c i))
    (hb : ∀ i, M.IsBase (fiber b i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3) :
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
  exact rectangle_contradiction L C hc hb hr ⟨i,hi⟩ ⟨j,hj⟩ (by omega)
    (fun i hi j hj ↦ (hpair i hi j hj).1) (fun i hi ↦ (hpair i hi j hj).2.2)
    (fun j hj ↦ (hpair i hi j hj).2.1)

end Rota.Partial
