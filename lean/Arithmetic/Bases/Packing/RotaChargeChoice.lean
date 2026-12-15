import Arithmetic.Bases.Packing.RotaChargePrivate

/-! Counter minimization among the usable destinations of a fixed label. -/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


def allowed (M : Matroid α) (T : Set α) (c b : α → ι) (f : α) (R : Finset α)
    (P : ι ⊕ α → Finset (ι ⊕ α)) (x : α) (j : ι) : Prop :=
  x ∉ M.closure (base b f R j) ∧
  Absent (tag T c) (name b) f (tag T c x) (.inl j) ∧
  Sum.inl j ∉ P (tag T c x)

structure Chosen (M : Matroid α) (T : Set α) (c b : α → ι) (f : α) (R : Finset α)
    (P : ι ⊕ α → Finset (ι ⊕ α)) (n : ι → ℕ) (x : α) (j : ι) : Prop where
  mem : x ∈ R
  legal : allowed M T c b f R P x j
  quiet : x ∈ T → Quiet M T b f R
  least : ∀ k, allowed M T c b f R P x k → n j ≤ n k

omit [Fintype α] in
lemma choose (L : Ledger (tag T c) (name b) f R P U) (hb : ∀ i, M.IsBase (fiber b i))
    (n : ι → ℕ) (he : ∃ x ∈ R, ∃ j, allowed M T c b f R P x j) :
    ∃ x j, Chosen M T c b f R P n x j := by
  have hx : ∃ x ∈ R, (∃ j, allowed M T c b f R P x j) ∧ (x ∈ T → Quiet M T b f R) := by
    by_cases h : Quiet M T b f R
    · obtain ⟨x,hr,ht⟩ := he
      exact ⟨x,hr,ht,fun _ => h⟩
    unfold Quiet at h
    obtain ⟨k,hk⟩ := not_forall.mp h
    obtain ⟨x,hx,ho⟩ := Set.not_subset.mp hk
    exact ⟨x,hx.1,⟨k,ho,private_free L hb hx.1 hx.2 ho⟩,fun ht => (hx.2 ht).elim⟩
  obtain ⟨x,hr,⟨j,hj⟩,hp⟩ := hx
  let J := univ.filter (allowed M T c b f R P x)
  obtain ⟨l,hl,hm⟩ := J.exists_min_image n ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨x,l,hr,(mem_filter.mp hl).2,hp,fun k hk => hm _ (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

omit [Fintype ι] in
lemma row_size (hrow : ∀ i, (cells T c i).ncard ≤ t) (i : ι) :
    (row (tag T c) univ (.inl i)).card ≤ t := by
  rw [← Set.ncard_coe_finset]
  apply le_trans _ (hrow i)
  exact Set.ncard_le_ncard fun _ h => tag_left.mp (mem_filter.mp h).2

def locks (T : Set α) (c b : α → ι) (P : ι ⊕ α → Finset (ι ⊕ α)) (i : ι) : Finset ι :=
  univ.filter fun j => Sum.inl j ∈ P (.inl i) ∨ ∃ y ∈ T, c y = i ∧ b y = j

lemma locks_bound (L : Ledger (tag T c) (name b) f R P U)
    (hrow : ∀ i, (cells T c i).ncard ≤ t) (i : ι) :
    (locks T c b P i).card ≤ (t-1)+t := by
  let D := row (tag T c) univ (.inl i)
  have hs : (locks T c b P i).image (Sum.inl : ι → ι ⊕ α) ⊆ P (.inl i) ∪ D.image (name b) := by
    rintro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    rcases (mem_filter.mp hj).2 with hp|⟨y,ht,hc,hb⟩
    · exact mem_union_left _ hp
    exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
      ⟨mem_univ _,tag_left.mpr ⟨ht,hc⟩⟩,name_eq.mpr hb⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective] at hle
  have hd := row_size hrow i
  have hr := card_le_card (filter_subset_filter (fun x => tag T c x = .inl i) (subset_univ R))
  exact hle.trans (Nat.add_le_add ((L.rows _).trans
    (Nat.sub_le_sub_right (hr.trans hd) 1)) (card_image_le.trans hd))

lemma Chosen.cheaper (h : Chosen M T c b f R P n x j) (ht : x ∈ T)
    (hk : n k < n j) (hn : k ∉ locks T c b P (c x)) :
    x ∈ M.closure (base b f R k) := by
  by_contra ho
  apply hk.not_ge
  apply h.least
  refine ⟨ho,?_⟩
  rw [tag_left.mpr ⟨ht,rfl⟩]
  constructor
  · intro y _ hyb hyc
    exact hn (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨y,(tag_left.mp hyc).1,(tag_left.mp hyc).2,
      name_eq.mp hyb⟩⟩)
  exact fun hp => hn (mem_filter.mpr ⟨mem_univ _,Or.inl hp⟩)

end Rota.Charge
