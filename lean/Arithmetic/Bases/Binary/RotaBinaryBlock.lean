import Arithmetic.Bases.Binary.RotaBinarySystem

/-!
# One-bit obstructions and two-bit exchanges

When a single change is blocked, its least tight obstruction consists exactly
of the positions that can be changed simultaneously with it.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J K : Finset ι}
variable {w v : Word ι} {i j : ι}

/-- A pair of distinct positions admitting a simultaneous change. -/
def Linked (R : Rank (Side ι)) (I : Finset ι) (w : Word ι) (i j : ι) : Prop :=
  i ≠ j ∧ Feas R I (flip (flip w i) j)

theorem Linked.symm (h : Linked R I w i j) : Linked R I w j i :=
  ⟨Ne.symm h.1, by rw [flip_comm]; exact h.2⟩

theorem Linked.return (h : Linked R I w i j) (hw : Feas R I w) :
    Linked R I (flip (flip w i) j) i j := by
  refine ⟨h.1, ?_⟩
  rw [flip_comm (flip w i) j i, flip_flip, flip_flip]
  exact hw

/-- A tight obstruction to toggling position `i`. -/
structure Block (R : Rank (Side ι)) (I : Finset ι) (w : Word ι) (i : ι) (J : Finset ι) : Prop where
  sub : J ⊆ I.erase i
  tight : R.Tight (sel J w)
  spans : R.Spans (sel J w) {(i, !(w i))}

theorem Block.subset (hb : Block R I w i J) : J ⊆ I :=
  hb.sub.trans (erase_subset _ _)

theorem Block.notMem (hb : Block R I w i J) : i ∉ J :=
  fun hi ↦ notMem_erase _ _ (hb.sub hi)

theorem Block.prevents (hb : Block R I w i J) (hi : i ∈ I) (hvi : v i ≠ w i)
    (he : ∀ k ∈ J, v k = w k) : ¬ Feas R I v := by
  refine hb.tight.blocks hb.spans (by simp [hb.notMem]) ?_
  refine insert_subset (mem_sel.mpr ⟨hi, Bool.eq_not_of_ne hvi⟩) ?_
  rw [← sel_congr he]
  exact sel_mono v hb.subset

theorem Block.inter (h : Block R I w i J) (h' : Block R I w i K) (hw : Feas R I w) :
    Block R I w i (J ∩ K) := by
  have hi := hw.indep.subset (union_subset (sel_mono w h.subset) (sel_mono w h'.subset))
  refine ⟨inter_subset_left.trans h.sub, ?_, ?_⟩
  · rw [sel_inter]
    exact h.tight.inter h'.tight hi
  · rw [sel_inter]
    exact h.tight.spans_inter h'.tight hi h.spans h'.spans

theorem Feas.block (hw : Feas R I w) (hi : i ∈ I) (hf : ¬ Feas R I (flip w i)) :
    ∃ J, Block R I w i J := by
  rw [Feas, sel_flip hi] at hf
  obtain ⟨A, hA, ht, hs⟩ := (hw.subset (erase_subset i I)).indep.blocker hf
  obtain ⟨J, hJ, rfl⟩ := subset_sel_iff.mp hA
  exact ⟨J, hJ, ht, hs⟩

theorem Feas.min_block (hw : Feas R I w) (hi : i ∈ I) (hf : ¬ Feas R I (flip w i)) :
    ∃ J, Block R I w i J ∧ ∀ K, Block R I w i K → J ⊆ K := by
  let F := I.powerset.filter (Block R I w i)
  have hmem : ∀ J, J ∈ F ↔ Block R I w i J := by
    intro J
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_powerset.mpr h.subset, h⟩⟩
  obtain ⟨K, hk⟩ := hw.block hi hf
  obtain ⟨J, hj, hm⟩ := exists_min_image F Finset.card ⟨K, (hmem _).mpr hk⟩
  have hb := (hmem _).mp hj
  refine ⟨J, hb, fun X hx ↦ ?_⟩
  have he := eq_of_subset_of_card_le (show J ∩ X ⊆ J from inter_subset_left)
    (hm _ ((hmem _).mpr (hb.inter hx hw)))
  exact he ▸ (show J ∩ X ⊆ X from inter_subset_right)

theorem Valid.complete_bit (hR : Valid R I) (hi : i ∈ I) (hw : Feas R (I.erase i) w) :
    Feas R I w ∨ Feas R I (flip w i) := by
  obtain ⟨b, hb⟩ := hR.one_more hi hw.indep (by
    rw [card_sel]; exact card_lt_card (erase_ssubset hi))
  by_cases he : b = w i
  · left; rw [Feas, sel_erase hi, ← he]; exact hb
  · right; rw [Feas, sel_flip hi, ← Bool.eq_not_of_ne he]; exact hb

/-- A canonical support, defined without choosing a minimal blocking set. -/
def links (R : Rank (Side ι)) (I : Finset ι) (w : Word ι) (i : ι) : Finset ι :=
  I.filter (Linked R I w i)

@[simp] theorem mem_links : j ∈ links R I w i ↔ j ∈ I ∧ Linked R I w i j := mem_filter

theorem Valid.block_links (hR : Valid R I) (hw : Feas R I w)
    (hi : i ∈ I) (hf : ¬ Feas R I (flip w i)) : Block R I w i (links R I w i) := by
  obtain ⟨J, hb, hm⟩ := hw.min_block hi hf
  have he : links R I w i = J := by
    ext j
    rw [mem_links]
    constructor
    · rintro ⟨_, hij, hfe⟩
      by_contra hn
      refine hb.prevents hi ?_ ?_ hfe
      · rw [flip_other _ hij, flip_self]
        simp
      · intro k hk
        have hki : k ≠ i := (mem_erase.mp (hb.sub hk)).1
        have hkj : k ≠ j := fun he ↦ hn (he ▸ hk)
        rw [flip_other _ hkj, flip_other _ hki]
    · intro hj
      obtain ⟨hji, hjI⟩ := mem_erase.mp (hb.sub hj)
      have hi' : i ∈ I.erase j := mem_erase.mpr ⟨Ne.symm hji, hi⟩
      have hp : Feas R (I.erase j) (flip w i) := by
        by_contra hn
        obtain ⟨K, hk⟩ := (hw.subset (erase_subset j I)).block hi' hn
        have hk' : Block R I w i K := by
          refine ⟨?_, hk.tight, hk.spans⟩
          intro k h
          exact mem_erase.mpr ⟨(mem_erase.mp (hk.sub h)).1, (erase_subset _ _ (hk.subset h))⟩
        exact notMem_erase _ _ (hk.subset (hm _ hk' hj))
      exact ⟨hjI, Ne.symm hji, (hR.complete_bit hjI hp).resolve_left hf⟩
  rw [he]
  exact hb

theorem Block.cover (ha : Block R I w i J) (hb : Block R I w j K)
    (hw : Feas R I w) (hR : Valid R I) (hji : i ∈ K) : J ∪ K = I := by
  have hsub := union_subset ha.subset hb.subset
  have ht := ha.tight.union hb.tight (hw.indep.subset
    (union_subset (sel_mono _ ha.subset) (sel_mono _ hb.subset)))
  rw [← sel_union] at ht
  have hs : R.Spans (sel (J ∪ K) w) (pair i) := by
    rw [pair_eq i (w i), ← singleton_union]
    exact (Rank.Spans.of_subset R (singleton_subset_iff.mpr
      (mem_sel.mpr ⟨mem_union.mpr (.inr hji), rfl⟩))).union
      (ha.spans.mono (sel_mono _ subset_union_left))
  have he := hs.le
  rw [ht.eq, card_sel, hR.joint i (hb.subset hji)] at he
  exact eq_of_subset_of_card_le hsub he

theorem Valid.links_cover (hR : Valid R I) (hw : Feas R I w)
    (hi : i ∈ I) (hj : j ∈ I) (hij : Linked R I w i j)
    (fi : ¬ Feas R I (flip w i)) (fj : ¬ Feas R I (flip w j)) :
    links R I w i ∪ links R I w j = I :=
  (hR.block_links hw hi fi).cover (hR.block_links hw hj fj) hw hR
    (mem_links.mpr ⟨hi, hij.symm⟩)

theorem Valid.toward (hR : Valid R I) (hw : Feas R I w) (hv : Feas R I v)
    (hi : i ∈ I) (hi' : v i ≠ w i) (hf : ¬ Feas R I (flip w i)) :
    ∃ j ∈ I, v j ≠ w j ∧ Linked R I w i j := by
  by_contra! hn
  refine (hR.block_links hw hi hf).prevents hi hi' ?_ hv
  intro j hj
  obtain ⟨hjI, hl⟩ := mem_links.mp hj
  exact by_contra fun h ↦ hn j hjI h hl

end Rota.Binary
