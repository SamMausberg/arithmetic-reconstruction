import Arithmetic.Bases.Exceptional.RotaTwoRowsAggregate
import Arithmetic.Bases.Binary.RotaBinaryMatroid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Completing the last two rows of a basis array

Given independent prefixes of size n−2, assume no remaining element is a
loop in any slot projection. If their projected ranks sum to at least twice
the original rank on every subset of the remaining two rows, both rows can
be ordered so that all columns are bases.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] [Fintype ι]
variable {M : Matroid α} {B C E : Finset α} {F : ι → Finset α}

theorem Orders.bijOn {s : ι → α} (hs : Orders B s) (hc : B.card = Fintype.card ι) :
    Set.BijOn s Set.univ (B : Set α) := by
  refine ⟨fun i _ ↦ hs.mem i, hs.inj.injOn, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hs.onto hc hx
  exact ⟨i, Set.mem_univ _, hi⟩

omit [DecidableEq α] in
theorem base_card (hr : M.eRank = Fintype.card ι) (hB : M.IsBase B) :
    B.card = Fintype.card ι := by
  have he := hB.encard_eq_eRank
  rw [hr, Set.encard_coe_eq_coe_finsetCard] at he
  exact Nat.cast_inj.mp he

theorem base_indep (hB : M.IsBase B) : (ofMatroid M).Indep B :=
  fun _ hs ↦ (ofMatroid_indep.mp (hB.indep.subset (coe_subset.mpr hs))).ge

theorem projection_of_loopless (hr : M.eRank = Fintype.card ι)
    (hf : ∀ i, M.Indep (F i)) (hs : ∀ i, (F i).card + 2 = Fintype.card ι)
    (he : ↑E ⊆ M.E) (hl : ∀ i, ∀ x ∈ E, x ∉ M.closure (F i)) (i : ι) :
    Projection ((ofMatroid M).contract (F i)) E := by
  have hh := ofMatroid_indep.mp (hf i)
  constructor
  · intro A
    have := ofMatroid_upper hr (F i ∪ A)
    have := hs i
    rw [Rank.contract_apply]
    omega
  intro x hx
  have h : x ∈ M.E \ M.closure (F i) := ⟨he hx, hl i x hx⟩
  have hi := Matroid.eRk_insert_eq_add_one h
  rw [← coe_insert, ← ofMatroid_coe, ← ofMatroid_coe] at hi
  have hi' : ofMatroid M (insert x (F i)) = ofMatroid M (F i) + 1 := by exact_mod_cast hi
  rw [Rank.contract_apply, union_singleton, hi']
  omega

/-- The projection inequality with the contracted ranks added back on both sides. -/
def RankSum (M : Matroid α) (F : ι → Finset α) (E : Finset α) : Prop :=
  ∀ A ⊆ E, 2 * M.eRk A + ∑ i, M.eRk (F i) ≤ ∑ i, M.eRk (↑(F i) ∪ ↑A)

theorem RankSum.aggregate (ha : RankSum M F E) :
    Aggregate (ofMatroid M) (fun i ↦ (ofMatroid M).contract (F i)) E := by
  intro A hA
  have hle : 2 * ofMatroid M A + ∑ i, ofMatroid M (F i) ≤ ∑ i, ofMatroid M (F i ∪ A) := by
    apply (Nat.cast_le (α := ℕ∞)).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ofMatroid_coe, coe_union]
    exact ha A hA
  have he : (∑ i, (ofMatroid M).contract (F i) A) + ∑ i, ofMatroid M (F i) =
      ∑ i, ofMatroid M (F i ∪ A) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ ↦ Rank.contract_add _ _ _)
  exact Nat.le_of_add_le_add_right (hle.trans_eq he.symm)

theorem base_of_pair (hr : M.eRank = Fintype.card ι)
    (hf : ∀ i, M.Indep (F i)) (hs : ∀ i, (F i).card + 2 = Fintype.card ι)
    {i : ι} {x y : α} (hxy : 2 ≤ (ofMatroid M).contract (F i) {x,y}) :
    M.IsBase (↑(F i) ∪ {x,y}) := by
  have hc : (F i ∪ {x,y}).card ≤ Fintype.card ι := by
    have := card_union_le (F i) {x,y}
    have := card_insert_le x {y}
    rw [card_singleton] at this
    have := hs i
    omega
  have he := (ofMatroid M).contract_add (F i) {x,y}
  rw [ofMatroid_indep.mp (hf i)] at he
  have hb := ofMatroid_base hr hc (by have := hs i; omega)
  simpa only [coe_union, coe_insert, coe_singleton] using hb

/-- Two-row completion under the no-loop and aggregate rank conditions. -/
theorem complete_matroid (hr : M.eRank = Fintype.card ι) (hB : M.IsBase B) (hC : M.IsBase C)
    (hf : ∀ i, M.Indep (F i)) (hs : ∀ i, (F i).card + 2 = Fintype.card ι)
    (hl : ∀ i, ∀ x ∈ B ∪ C, x ∉ M.closure (F i)) (ha : RankSum M F (B ∪ C)) :
    ∃ s t : ι → α, Set.BijOn s Set.univ (B : Set α) ∧ Set.BijOn t Set.univ (C : Set α) ∧
      ∀ i, M.IsBase (↑(F i) ∪ {s i,t i}) := by
  have hbc := base_card hr hB
  have hcc := base_card hr hC
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have hb : B = ∅ := card_eq_zero.mp (by simpa using hbc)
    have hc : C = ∅ := card_eq_zero.mp (by simpa using hcc)
    let s : ι → α := isEmptyElim
    have ho : Orders (∅ : Finset α) s :=
      ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
    subst B C
    exact ⟨s, s, ho.bijOn hbc, ho.bijOn hcc, fun i ↦ isEmptyElim i⟩
  | inr h =>
    obtain ⟨x, _⟩ := card_pos.mp (hbc.symm ▸ Fintype.card_pos (α := ι) : 0 < B.card)
    haveI : Nonempty α := ⟨x⟩
    have he : ↑(B ∪ C) ⊆ M.E := by
      rw [coe_union]
      exact Set.union_subset hB.subset_ground hC.subset_ground
    obtain ⟨s, t, hs', ht', hp⟩ := complete hbc hcc (base_indep hB) (base_indep hC)
      (projection_of_loopless hr hf hs he hl) ha.aggregate
    exact ⟨s, t, hs'.bijOn hbc, ht'.bijOn hcc, fun i ↦ base_of_pair hr hf hs (hp i)⟩

end Rota.TwoRows
