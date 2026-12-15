import Arithmetic.Bases.Packing.MatroidPathLedger
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The one-unit imbalance creates a rectangle of excess total width.
Bounds on the number of charged incidences force a usable pair. -/

namespace Rota.Path
open Finset

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma layers (t : ι → ℕ) (r : ℕ) (ht : ∀ i, t i ≤ r) :
    ∑ k ∈ range r, (univ.filter (fun i ↦ k < t i)).card = ∑ i, t i := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_filter]
  have he : (range r).filter (fun k ↦ k < t i) = range (t i) := by
    ext k
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hk ↦ lt_of_lt_of_le hk (ht i))
  rw [he, card_range]

omit [DecidableEq ι] in
lemma rectangle (t s : ι → ℕ) (r : ℕ) (ht : ∀ i, t i ≤ r) (hs : ∀ i, s i ≤ r)
    (h : (∑ i, s i) < ∑ i, t i) :
    ∃ k < r, Fintype.card ι < (univ.filter fun i ↦ k < t i).card +
      (univ.filter fun j ↦ s j ≤ k).card := by
  by_contra hno
  apply h.not_ge
  rw [← layers t r ht, ← layers s r hs]
  apply sum_le_sum
  intro k hk
  have h₁ := Nat.le_of_not_gt (fun h ↦ hno ⟨k, mem_range.mp hk, h⟩)
  have h₂ := filter_card_add_filter_neg_card_eq_card (s := univ) (fun j ↦ k < s j)
  simp only [not_lt, card_univ] at h₂
  omega

variable {c b : α → ι} {f : α} {R : Finset α} {P U : ι → Finset ι} {r : ℕ}

omit [Fintype α] in
lemma imbalance (c b : α → ι) (hf : f ∈ R) :
    (∑ j, (col b f R j).card) < ∑ i, (row c R i).card := by
  have hc : (∑ i, (row c R i).card) = R.card := by
    simpa [row] using sum_card_fiberwise_eq_card_filter R univ c
  have hb : (∑ j, (col b f R j).card) = (R.erase f).card := by
    have he : ∀ j, col b f R j = (R.erase f).filter (fun x ↦ b x = j) := by
      intro j
      rw [← filter_ne', filter_filter]
      rfl
    simp_rw [he]
    simpa using sum_card_fiberwise_eq_card_filter (R.erase f) univ b
  rw [hc, hb]
  have := card_erase_add_one hf
  omega

/-- Some cell with a positive marking imbalance is neither occupied nor
charged against its row. A charged cell is also charged against its column. -/
lemma Ledger.usable (L : Ledger c b f R P U) (hf : f ∈ R)
    (hw : 4 * r ≤ Fintype.card ι + 3)
    (hc : ∀ i, (univ.filter (fun x ↦ c x = i)).card ≤ r)
    (hb : ∀ j, (univ.filter (fun x ↦ b x = j)).card ≤ r) :
    ∃ i j, (col b f R j).card < (row c R i).card ∧ Absent c b f i j ∧ j ∉ P i := by
  have hrows : ∀ i, (row c R i).card ≤ r :=
    fun i ↦ (card_le_card (filter_subset_filter _ (subset_univ R))).trans (hc i)
  have hcols : ∀ j, (col b f R j).card ≤ r := by
    intro j
    refine le_trans (card_le_card ?_) (hb j)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩
  obtain ⟨k, hk, hrect⟩ :=
    rectangle _ _ r hrows hcols (imbalance c b hf)
  let I := univ.filter fun i ↦ k < (row c R i).card
  let J := univ.filter fun j ↦ (col b f R j).card ≤ k
  change Fintype.card ι < I.card + J.card at hrect
  have hI : I.Nonempty := card_pos.mp (by have := J.card_le_univ; omega)
  have hJ : J.Nonempty := card_pos.mp (by have := I.card_le_univ; omega)
  by_contra hstall
  have blocked : ∀ i ∈ I, ∀ j ∈ J, j ∈ P i ∨ ∃ y, y ≠ f ∧ b y = j ∧ c y = i := by
    intro i hi j hj
    by_cases hp : j ∈ P i
    · exact Or.inl hp
    right
    by_contra hno
    have hfree : Absent c b f i j :=
      fun y hy hy' hy'' ↦ hno ⟨y, hy, hy', hy''⟩
    exact hstall ⟨i, j, lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hi).2,
      hfree, hp⟩
  obtain ⟨i, hi⟩ := hI
  have hJbound : J.card < 2 * r := by
    have hsub : J ⊆ P i ∪ (row c univ i).image b := by
      intro j hj
      rcases blocked i hi j hj with hp | ⟨y, _, hy, hy'⟩
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy'⟩, hy⟩)
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    have h₂ : ((row c univ i).image b).card ≤ r := card_image_le.trans (hc i)
    have h₃ := L.rows i
    have h₄ := hrows i
    omega
  obtain ⟨j, hj⟩ := hJ
  let D := (col b f univ j).filter fun y ↦ c y ∈ I
  have hsub : I ⊆ U j ∪ D.image c := by
    intro a ha
    rcases blocked a ha j hj with hp | ⟨y, hy, hy', hy''⟩
    · exact mem_union_left _ (L.paid _ _ hp)
    · exact mem_union_right _ (mem_image.mpr
        ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy, hy'⟩, hy'' ▸ ha⟩, hy''⟩)
  have hD : D.card ≤ r := by
    refine le_trans (card_le_card ?_) (hb j)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hx).1).2.2⟩
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ : (D.image c).card ≤ D.card := card_image_le
  have h₃ := L.cols j
  have h₄ : (col b f R j).card ≤ k := (mem_filter.mp hj).2
  -- At the boundary k = r - 1, all labels of colours in I are marked.
  have hfull : ∀ a ∈ I, row c R a = row c univ a := by
    intro a ha
    apply eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ R))
    have h₅ : k < (row c R a).card := (mem_filter.mp ha).2
    have hh : r ≤ (row c R a).card := by omega
    exact (hc a).trans hh
  have hsub' : D ⊆ col b f R j := by
    intro z hz
    obtain ⟨hc', hi'⟩ := mem_filter.mp hz
    have hmark : z ∈ row c R (c z) := by
      rw [hfull _ hi']
      exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hmark).1, (mem_filter.mp hc').2⟩
  have := card_le_card hsub'
  omega

end Rota.Path
