import Arithmetic.Bases.Binary.RotaBinaryPin
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite partition lemma for representative systems

A cover by Rado-independent parts exists exactly under the summed rank
inequalities. Tight subsets are separated using ordinary contraction. If there
is no proper nonempty tight subset we can pin one item in a single part.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary.Rank

variable {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] {R : β → Rank α} {I J : Finset α}

def Capacity (R : β → Rank α) (I : Finset α) : Prop :=
  ∀ J ⊆ I, J.card ≤ ∑ b, R b J

def cell (I : Finset α) (f : α → β) (b : β) : Finset α := I.filter (f · = b)

omit [Fintype β] [DecidableEq α] in
@[simp] theorem mem_cell {f : α → β} {b : β} {x : α} :
    x ∈ cell I f b ↔ x ∈ I ∧ f x = b := mem_filter

omit [DecidableEq β] in
theorem Capacity.subset (h : Capacity R I) (hJI : J ⊆ I) : Capacity R J :=
  fun _ hs ↦ h _ (hs.trans hJI)

omit [DecidableEq β] in
theorem Capacity.contract (h : Capacity R I) (hJI : J ⊆ I)
    (ht : J.card = ∑ b, R b J) : Capacity (fun b ↦ (R b).contract J) (I \ J) := by
  intro A hA
  have hsub : J ∪ A ⊆ I := union_subset hJI (hA.trans sdiff_subset)
  have hdis : Disjoint J A := Disjoint.mono_right hA disjoint_sdiff
  have hle := h _ hsub
  rw [card_union_of_disjoint hdis, ht] at hle
  have he : (∑ b, (R b).contract J A) + ∑ b, R b J = ∑ b, R b (J ∪ A) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ ↦ (R b).contract_add J A
  change A.card ≤ ∑ b, (R b).contract J A
  omega

private theorem pin_capacity {x : α} (h : Capacity R I) (hx : x ∈ I)
    (hslack : ∀ J ⊂ I, J.Nonempty → J.card ≠ ∑ b, R b J)
    (b : β) (hb : 0 < R b {x}) :
    Capacity (fun k ↦ if k = b then (R b).pin x hb else R k) (I.erase x) := by
  intro A hA
  by_cases ha : A.Nonempty
  · have hs : A ⊂ I := ⟨hA.trans (erase_subset _ _), fun hf ↦
      notMem_erase x I (hA (hf hx))⟩
    have hlt := Nat.lt_of_le_of_ne (h A hs.1) (hslack A hs ha)
    have hp := le_pin_add_one hb A
    let Q := fun k ↦ if k = b then (R b).pin x hb else R k
    have he : ∑ k ∈ univ.erase b, Q k A = ∑ k ∈ univ.erase b, R k A := by
      refine sum_congr rfl fun k hk ↦ ?_
      simp [Q, (mem_erase.mp hk).1]
    change A.card ≤ ∑ k, Q k A
    rw [← sum_erase_add _ _ (mem_univ b), he, show Q b = (R b).pin x hb by simp [Q]]
    rw [← sum_erase_add _ _ (mem_univ b)] at hlt
    omega
  · have he := not_nonempty_iff_eq_empty.mp ha
    rw [he, card_empty]
    exact Nat.zero_le _

/-- The partition can use different polymatroids on the same items. -/
theorem partition [Nonempty β] (h : Capacity R I) :
    ∃ f : α → β, ∀ b, (R b).Indep (cell I f b) := by
  induction I using Finset.strongInductionOn generalizing R
  case _ I ih =>
    obtain rfl | hne := I.eq_empty_or_nonempty
    · exact ⟨fun _ ↦ Classical.arbitrary _, fun b ↦ by simp [cell]⟩
    by_cases ht : ∃ J ⊂ I, J.Nonempty ∧ J.card = ∑ b, R b J
    · obtain ⟨J, hJ, ⟨x, hx⟩, ht⟩ := ht
      have hrest : I \ J ⊂ I := ⟨sdiff_subset, fun h ↦
        (mem_sdiff.mp (h (hJ.1 hx))).2 hx⟩
      obtain ⟨f, hf⟩ := ih J hJ (h.subset hJ.1)
      obtain ⟨g, hg⟩ := ih (I \ J) hrest (h.contract hJ.1 ht)
      refine ⟨fun y ↦ if y ∈ J then f y else g y, fun b ↦ ?_⟩
      have hh := (hf b).union_contract (filter_subset _ _) (hg b)
      apply hh.subset
      intro y hy
      obtain ⟨hyI, hby⟩ := mem_cell.mp hy
      by_cases hyJ : y ∈ J
      · exact mem_union.mpr (.inl (mem_cell.mpr ⟨hyJ, by simpa [hyJ] using hby⟩))
      · exact mem_union.mpr (.inr (mem_cell.mpr ⟨mem_sdiff.mpr ⟨hyI, hyJ⟩,
          by simpa [hyJ] using hby⟩))
    obtain ⟨x, hx⟩ := hne
    have hpos : 0 < ∑ b, R b {x} :=
      lt_of_lt_of_le (by simp) (h _ (singleton_subset_iff.mpr hx))
    obtain ⟨b, _, hb⟩ := (sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hpos
    have hslack : ∀ J ⊂ I, J.Nonempty → J.card ≠ ∑ b, R b J :=
      fun J hJ hne' he ↦ ht ⟨J, hJ, hne', he⟩
    obtain ⟨f, hf⟩ := ih (I.erase x) (erase_ssubset hx) (pin_capacity h hx hslack b hb)
    refine ⟨fun y ↦ if y = x then b else f y, fun k ↦ ?_⟩
    by_cases hkb : k = b
    · subst k
      have hsub : x ∉ cell (I.erase x) f b := by simp
      have hh := hf b
      rw [if_pos rfl, pin_indep_iff hb hsub] at hh
      apply hh.subset
      intro y hy
      obtain ⟨hyI, hby⟩ := mem_cell.mp hy
      by_cases hyx : y = x
      · exact mem_insert.mpr (.inl hyx)
      · exact mem_insert.mpr (.inr (mem_cell.mpr ⟨mem_erase.mpr ⟨hyx, hyI⟩,
          by simpa [hyx] using hby⟩))
    · have hh := hf k
      rw [if_neg hkb] at hh
      apply hh.subset
      intro y hy
      obtain ⟨hyI, hby⟩ := mem_cell.mp hy
      have hyx : y ≠ x := fun he ↦ hkb (by simpa [he] using hby.symm)
      exact mem_cell.mpr ⟨mem_erase.mpr ⟨hyx, hyI⟩, by simpa [hyx] using hby⟩

/-- Special case used for the complementary inside choices. -/
theorem partition_two {P Q : Rank α} (h : ∀ J ⊆ I, J.card ≤ P J + Q J) :
    ∃ f : α → Bool, P.Indep (cell I f true) ∧ Q.Indep (cell I f false) := by
  let R : Bool → Rank α := fun b ↦ if b then P else Q
  have hc : Capacity R I := by
    intro J hJ
    simpa [Fintype.sum_bool, R] using h J hJ
  obtain ⟨f, hf⟩ := partition hc
  exact ⟨f, hf true, hf false⟩

end Rota.Binary.Rank
