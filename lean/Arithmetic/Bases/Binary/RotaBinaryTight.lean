import Arithmetic.Bases.Binary.RotaBinarySplit

/-!
# Tight proper subsets and admissible pins

Balance is an inequality on the labels of the sides themselves. This makes
the tight family closed under union and intersection by submodularity.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R S : Rank (Side ι)} {I : Finset ι}
variable {X Y : Finset (Side ι)} {w : Word ι} {i : ι} {b : Bool}

/-- A proper tight subset of side labels. -/
structure Barrier (R : Rank (Side ι)) (I : Finset ι) (X : Finset (Side ι)) : Prop where
  sub : X ⊆ offered I
  proper : R X < I.card
  tight : X.card = 2 * R X

theorem Barrier.one (hx : Barrier R I X) (hv : Valid R I) (hi : i ∈ I)
    (hin : (i,b) ∈ X) : (i,!b) ∉ X := by
  intro hn
  have hs : pair i ⊆ X := by
    rw [pair_eq i b]
    exact insert_subset hin (singleton_subset_iff.mpr hn)
  have ht := R.mono hs
  rw [hv.joint i hi] at ht
  exact hx.proper.not_ge ht

theorem Barrier.eq_sel (hx : Barrier R I X) (hv : Valid R I)
    (h : ∀ i ∈ I, (i,w i) ∈ X) : X = sel I w := by
  refine Subset.antisymm ?_ (sel_subset_iff.mpr h)
  rintro ⟨i,b⟩ hi
  have hiI := mem_offered.mp (hx.sub hi)
  refine mem_sel.mpr ⟨hiI, ?_⟩
  by_contra hn
  exact hx.one hv hiI hi (by rw [← Bool.eq_not_of_ne hn]; exact h i hiI)

theorem Barrier.selectors (hx : Barrier R I X) (hy : Barrier S I Y)
    (hv : Valid R I) (hw : Valid S I) (hcover : offered I ⊆ X ∪ Y) :
    ∃ u, X = sel I u ∧ Y = sel I (opposite u) := by
  let u : Word ι := fun i ↦ decide ((i, true) ∈ X)
  have hh : ∀ i ∈ I, (i, u i) ∈ X ∧ (i, opposite u i) ∈ Y := by
    intro i hi
    have hT := mem_union.mp (hcover ((mem_offered (b := true)).mpr hi))
    have hF := mem_union.mp (hcover ((mem_offered (b := false)).mpr hi))
    by_cases ht : (i, true) ∈ X
    · have hf := hF.resolve_left (hx.one hv hi ht)
      simpa [u, ht] using hf
    · have hyT := hT.resolve_left ht
      have hxF := hF.resolve_right (hy.one hw hi hyT)
      simp [u, ht, hyT, hxF]
  exact ⟨u, hx.eq_sel hv (fun i hi ↦ (hh i hi).1),
    hy.eq_sel hw (fun i hi ↦ (hh i hi).2)⟩

theorem Barrier.union (hx : Barrier R I X) (hy : Barrier R I Y) (hv : Valid R I)
    (hb : Balanced R I) (hn : ¬∃ u, SplitAt R I u) : Barrier R I (X ∪ Y) := by
  have hsub := union_subset hx.sub hy.sub
  have ht : (X ∪ Y).card = 2 * R (X ∪ Y) := by
    have h1 := hb _ hsub
    have h2 := hb _ (inter_subset_left.trans hx.sub : X ∩ Y ⊆ offered I)
    have := R.sub X Y
    have := card_union_add_card_inter X Y
    have := hx.tight
    have := hy.tight
    omega
  refine ⟨hsub, ?_, ht⟩
  by_contra! hfull
  have he : X ∪ Y = offered I := eq_of_subset_of_card_le hsub (by
    rw [card_offered]; omega)
  obtain ⟨u, hX, hY⟩ := hx.selectors hy hv hv he.ge
  apply hn
  have hl := hx.tight
  have hr := hy.tight
  rw [hX, card_sel] at hl
  rw [hY, card_sel] at hr
  exact ⟨u, hl.symm, hr.symm⟩

/-- A nonsplit balanced system has a greatest proper tight subset. -/
theorem greatest_barrier (hv : Valid R I) (hb : Balanced R I) (hp : 0 < I.card)
    (hn : ¬ ∃ u, SplitAt R I u) :
    ∃ X, Barrier R I X ∧ ∀ Y, Barrier R I Y → Y ⊆ X := by
  let L := (offered I).powerset.filter (Barrier R I)
  have hmem : ∀ X, X ∈ L ↔ Barrier R I X := fun _ ↦
    ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_powerset.mpr h.sub, h⟩⟩
  have hemp : Barrier R I ∅ := ⟨empty_subset _, by simpa using hp, by simp⟩
  obtain ⟨X, hx, hm⟩ := exists_max_image L Finset.card ⟨∅, (hmem _).mpr hemp⟩
  have hX := (hmem _).mp hx
  refine ⟨X, hX, fun Y hY ↦ ?_⟩
  have hu := hX.union hY hv hb hn
  have he := eq_of_subset_of_card_le (show X ⊆ X ∪ Y from subset_union_left)
    (hm _ ((hmem _).mpr hu))
  exact subset_union_right.trans (le_of_eq he.symm)

/-- A side outside every proper tight subset can be pinned without losing balance. -/
theorem Balanced.pin (hb : Balanced R I) (hi : i ∈ I)
    (hn : ∀ X, Barrier R I X → (i,b) ∉ X) :
    Balanced (R.pin (i,b) (hb.pos hi b)) (I.erase i) := by
  intro X hX
  have hX' := hX.trans (offered_mono (erase_subset _ _))
  have hx := hb X hX'
  have hxn : (i,b) ∉ X := fun hh ↦ notMem_erase _ _ (mem_offered.mp (hX hh))
  have hs : insert (i,b) X ⊆ offered I := insert_subset (mem_offered.mpr hi) hX'
  have ht := hb _ hs
  rw [card_insert_of_notMem hxn] at ht
  by_cases hlt : R X < I.card
  · by_cases hdrop : R.Spans X {(i,b)}
    · have hh : R (insert (i,b) X) = R X := Rank.spans_singleton_iff.mp hdrop
      have hnot : (insert (i,b) X).card ≠ 2 * R (insert (i,b) X) := fun he ↦
        hn _ ⟨hs, hh.trans_lt hlt, he⟩ (mem_insert_self _ _)
      rw [card_insert_of_notMem hxn] at hnot
      rw [Rank.pin_apply]
      omega
    · have hkept := (Rank.pin_drop_iff (hb.pos hi b) X).not.mpr hdrop
      omega
  · have hcard := card_le_card hX
    rw [card_offered] at hcard
    have := card_erase_add_one hi
    have := Rank.le_pin_add_one (hb.pos hi b) X
    omega

end Rota.Binary
