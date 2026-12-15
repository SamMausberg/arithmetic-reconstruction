import Arithmetic.Bases.Binary.RotaBinaryRank

/-!
# Contracting a set, pinning one representative, and replacing items by sets
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary.Rank

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Rank α} {A B C : Finset α} {x : α}

/-- Ordinary contraction of all the rank in a set. -/
def contract (R : Rank α) (A : Finset α) : Rank α where
  val B := R (A ∪ B) - R A
  empty := by simp
  mono := fun h ↦ Nat.sub_le_sub_right (R.mono (union_subset_union_right h)) _
  sub B C := by
    have hs := R.sub (A ∪ B) (A ∪ C)
    have he : A ∪ B ∪ (A ∪ C) = A ∪ (B ∪ C) := by
      ext y
      simp
      tauto
    rw [← union_inter_distrib_left, he] at hs
    have hi := R.mono (show A ⊆ A ∪ B ∩ C from subset_union_left)
    have hu := R.mono (show A ⊆ A ∪ (B ∪ C) from subset_union_left)
    omega

theorem contract_apply (R : Rank α) (A B : Finset α) :
    R.contract A B = R (A ∪ B) - R A := rfl

theorem contract_add (R : Rank α) (A B : Finset α) :
    R.contract A B + R A = R (A ∪ B) :=
  Nat.sub_add_cancel (R.mono subset_union_left)

theorem Indep.union_contract (h : R.Indep A) (hAC : A ⊆ C) (h' : (R.contract C).Indep B) :
    R.Indep (A ∪ B) := by
  intro D hD
  have hDC : D ∩ C ⊆ A := by
    intro y hy
    obtain ⟨hyd, hyc⟩ := mem_inter.mp hy
    rcases mem_union.mp (hD hyd) with hya | hyb
    · exact hya
    have hh := h' {y} (singleton_subset_iff.mpr hyb)
    rw [contract_apply, union_eq_left.mpr (singleton_subset_iff.mpr hyc), Nat.sub_self,
      card_singleton] at hh
    omega
  have hDb : D \ C ⊆ B := by
    intro y hy
    obtain ⟨hyd, hyc⟩ := mem_sdiff.mp hy
    exact (mem_union.mp (hD hyd)).resolve_left (fun ha ↦ hyc (hAC ha))
  have h1 := h _ hDC
  have h2 := h' _ hDb
  have h3 := R.contract_add C (D \ C)
  have he : C ∪ (D \ C) = D ∪ C := by
    ext y
    simp
    tauto
  rw [he] at h3
  have hs := R.sub D C
  have hc := card_sdiff_add_card_inter D C
  omega

private theorem pin_sub (R : Rank α) (x : α) (hx : 0 < R {x}) (A B : Finset α) :
    min (R (A ∩ B)) (R (insert x (A ∩ B)) - 1) +
        min (R (A ∪ B)) (R (insert x (A ∪ B)) - 1) ≤
      min (R A) (R (insert x A) - 1) + min (R B) (R (insert x B) - 1) := by
  have h00 := R.sub A B
  have h11 := R.sub (insert x A) (insert x B)
  rw [← insert_inter_distrib, ← insert_union_distrib] at h11
  have h01 := R.sub A (insert x B)
  rw [union_insert] at h01
  have h10 := R.sub (insert x A) B
  rw [insert_union] at h10
  have hl := R.mono (inter_subset_inter (Subset.refl A) (subset_insert x B))
  have hr := R.mono (inter_subset_inter (subset_insert x A) (Subset.refl B))
  have hi := R.mono (singleton_subset_iff.mpr (mem_insert_self x (A ∩ B)))
  have hu := R.mono (singleton_subset_iff.mpr (mem_insert_self x (A ∪ B)))
  omega

/-- Pin one representative of a positive-rank item. This operation removes
only one unit of rank, even when the item itself has large rank. -/
def pin (R : Rank α) (x : α) (hx : 0 < R {x}) : Rank α where
  val A := min (R A) (R (insert x A) - 1)
  empty := by simp
  mono := fun h ↦ min_le_min (R.mono h)
    (Nat.sub_le_sub_right (R.mono (insert_subset_insert x h)) _)
  sub := pin_sub R x hx

theorem pin_apply (R : Rank α) (x : α) (hx : 0 < R {x}) (A : Finset α) :
    R.pin x hx A = min (R A) (R (insert x A) - 1) := rfl

theorem pin_le (hx : 0 < R {x}) (A : Finset α) : R.pin x hx A ≤ R A := min_le_left _ _

theorem le_pin_add_one (hx : 0 < R {x}) (A : Finset α) : R A ≤ R.pin x hx A + 1 := by
  have := R.mono (subset_insert x A)
  rw [pin_apply]
  omega

theorem pin_drop_iff (hx : 0 < R {x}) (A : Finset α) :
    R.pin x hx A < R A ↔ R.Spans A {x} := by
  have := R.mono (subset_insert x A)
  have := R.mono (singleton_subset_iff.mpr (mem_insert_self x A))
  rw [pin_apply, spans_singleton_iff]
  omega

/-- The rank inequalities after pinning are exactly the old inequalities
with the additional requested item. -/
theorem pin_indep_iff (hx : 0 < R {x}) (hne : x ∉ A) :
    (R.pin x hx).Indep A ↔ R.Indep (insert x A) := by
  constructor
  · intro h B hb
    have hsub : B.erase x ⊆ A := subset_insert_iff.mp hb
    have hle := h _ hsub
    rw [pin_apply] at hle
    by_cases hxb : x ∈ B
    · have hc := card_erase_add_one hxb
      rw [insert_erase hxb] at hle
      have := R.mono (singleton_subset_iff.mpr hxb)
      omega
    rw [erase_eq_of_notMem hxb] at hle
    omega
  · intro h B hb
    have h1 := h B (hb.trans (subset_insert _ _))
    have h2 := h (insert x B) (insert_subset_insert x hb)
    rw [card_insert_of_notMem (show x ∉ B from fun hx ↦ hne (hb hx))] at h2
    rw [pin_apply]
    omega

/-- A new item is allowed to stand for a whole set of old items. -/
def expand (R : Rank α) (f : β → Finset α) : Rank β where
  val A := R (A.biUnion f)
  empty := by simp
  mono := fun h ↦ R.mono (biUnion_subset_biUnion_of_subset_left f h)
  sub A B := by
    have hi := R.mono (subset_inter
      (biUnion_subset_biUnion_of_subset_left f (show A ∩ B ⊆ A from inter_subset_left))
      (biUnion_subset_biUnion_of_subset_left f (show A ∩ B ⊆ B from inter_subset_right)))
    have he : (A ∪ B).biUnion f = A.biUnion f ∪ B.biUnion f := by
      ext y
      simp only [mem_biUnion, mem_union]
      constructor
      · rintro ⟨z, hz, hy⟩
        exact hz.imp (fun h ↦ ⟨z, h, hy⟩) (fun h ↦ ⟨z, h, hy⟩)
      · rintro (⟨z, hz, hy⟩ | ⟨z, hz, hy⟩)
        · exact ⟨z, .inl hz, hy⟩
        · exact ⟨z, .inr hz, hy⟩
    rw [he]
    exact (Nat.add_le_add_right hi _).trans (R.sub _ _)

theorem expand_apply (R : Rank α) (f : β → Finset α) (A : Finset β) :
    R.expand f A = R (A.biUnion f) := rfl

end Rota.Binary.Rank
