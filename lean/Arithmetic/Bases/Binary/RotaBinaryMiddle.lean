import Arithmetic.Bases.Binary.RotaBinaryComplement

/-!
# A missing middle layer forces a split

The complementary blockers are tight and the two sides at an end of the edge
jointly span, so each side spans its entire blocker. Applying this fact before
and after crossing the gap aligns every position to the same pair of flats.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J K : Finset ι}
variable {w u : Word ι} {a b i : ι} {h : ℕ} {X Y : Finset (Side ι)}

/-- The two sides of one position span two specified flats in some order. -/
def Aligned (R : Rank (Side ι)) (X Y : Finset (Side ι)) (i : ι) : Prop :=
  ∃ bit : Bool, R.Same {(i, bit)} X ∧ R.Same {(i, !bit)} Y

theorem Aligned.symm (h : Aligned R X Y i) : Aligned R Y X i := by
  obtain ⟨bit, hx, hy⟩ := h
  exact ⟨!bit, hy, by simpa using hx⟩

/-- Equality follows from the pair rank and additivity of the two tight supports. -/
theorem Valid.saturated (hv : Valid R I) (hi : i ∈ I)
    (hs : R X + R Y = I.card) (hx : R.Spans X (req w i))
    (hy : R.Spans Y (req (opposite w) i)) :
    R.Same (req w i) X ∧ R.Same (req (opposite w) i) Y := by
  have := hv.req_sum hi w
  have := hx.le
  have := hy.le
  exact ⟨⟨hx.reverse (by omega), hx⟩, ⟨hy.reverse (by omega), hy⟩⟩

theorem Low.sum_blocks (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b) :
    R (sel (links R I w b) w) + R (sel (links R I w a) w) = I.card := by
  rw [(hw.block hb hb').tight.eq, (hw.block ha ha').tight.eq, card_sel, card_sel,
    ← card_union_of_disjoint (hw.disjoint hb ha hb' ha' hab.symm),
    hw.cover hb ha hb' ha' hab.symm]

theorem Low.saturated (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b) :
    R.Same (req w a) (sel (links R I w b) w) ∧
      R.Same (req (opposite w) a) (sel (links R I w a) w) :=
  hw.valid.saturated ha (hw.sum_blocks ha hb ha' hb' hab)
    (Rank.Spans.of_subset R (req_sub w (mem_links.mpr ⟨ha, hab.symm⟩)))
    (hw.block ha ha').spans

theorem Low.align_miss (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b)
    (hi : i ∈ I) (hi' : w i ≠ u i) :
    Aligned R (req w a) (req (opposite w) a) i := by
  obtain ⟨px, py⟩ := hw.saturated ha hb ha' hb' hab
  have hh : i ∈ links R I w a ∪ links R I w b := by
    rw [hw.cover ha hb ha' hb' hab]; exact hi
  rcases mem_union.mp hh with hia | hib
  · have hai := (mem_links.mp hia).2
    obtain ⟨hx, hy⟩ := hw.saturated hi ha hi' ha' hai.symm
    rw [← hw.same_links ha hb hi ha' hb' hi' hab hai] at hy
    exact Aligned.symm ⟨w i, hx.trans py.symm, hy.trans px.symm⟩
  · have hbi := (mem_links.mp hib).2
    obtain ⟨hx, hy⟩ := hw.saturated hi hb hi' hb' hbi.symm
    rw [← hw.same_links hb ha hi hb' ha' hi' hab.symm hbi] at hy
    exact ⟨w i, hx.trans px.symm, hy.trans py.symm⟩

theorem Low.align (hw : Low R I u h w) (ha : a ∈ I) (hb : b ∈ I)
    (ha' : w a ≠ u a) (hb' : w b ≠ u b) (hab : Linked R I w a b)
    (hi : i ∈ I) : Aligned R (req w a) (req (opposite w) a) i := by
  by_cases hi' : w i ≠ u i
  · exact hw.align_miss ha hb ha' hb' hab hi hi'
  have he := not_ne_iff.mp hi'
  have hia : i ≠ a := fun eq ↦ ha' (eq ▸ he)
  have hib : i ≠ b := fun eq ↦ hb' (eq ▸ he)
  let v := flip (flip w a) b
  have hcross := hw.cross ha hb ha' hb' hab
  have hva : v a = opposite w a := by unfold v; rw [flip_other _ hab.1, flip_self]; rfl
  have hvb : v b = opposite w b := by unfold v; rw [flip_self, flip_other _ (Ne.symm hab.1)]; rfl
  have hvi : v i = w i := by unfold v; rw [flip_other _ hib, flip_other _ hia]
  have ha'' : v a ≠ opposite u a := by rw [hva]; simpa using ha'
  have hb'' : v b ≠ opposite u b := by rw [hvb]; simpa using hb'
  have hi'' : v i ≠ opposite u i := by rw [hvi, he]; simp
  have h := (hcross.align_miss ha hb ha'' hb'' (hab.return hw.feas) hi hi'').symm
  have he' : opposite v a = w a := by simp [hva]
  rwa [req_congr he', req_congr hva] at h

theorem split_of_aligned (hb : Balanced R I) (hs : R X + R Y = I.card)
    (ha : ∀ i ∈ I, Aligned R X Y i) : ∃ w, SplitAt R I w := by
  have choice : ∀ i, ∃ bit : Bool, i ∈ I →
      R.Same {(i, bit)} X ∧ R.Same {(i, !bit)} Y := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨bit, hx, hy⟩ := ha i hi
      exact ⟨bit, fun _ ↦ ⟨hx, hy⟩⟩
    exact ⟨false, fun h ↦ (hi h).elim⟩
  choose w hw using choice
  have hx : R.Spans X (sel I w) := by
    apply Rank.Spans.of_forall
    rintro ⟨i, b⟩ hi
    obtain ⟨hi', rfl⟩ := mem_sel.mp hi
    exact (hw i hi').1.2
  have hy : R.Spans Y (sel I (opposite w)) := by
    apply Rank.Spans.of_forall
    rintro ⟨i, b⟩ hi
    obtain ⟨hi', rfl⟩ := mem_sel.mp hi
    exact (hw i hi').2.2
  have hl := hb _ (sel_subset I w)
  have hr := hb _ (sel_subset I (opposite w))
  rw [card_sel] at hl hr
  have := hx.le
  have := hy.le
  exact ⟨w, by unfold SplitAt; omega⟩

/-- Missing the middle layer in any orientation forces both halves to be fixed. -/
theorem missing_middle (hR : Valid R I) (hb : Balanced R I)
    (he : I.card = 2 * h) (hg : Avoids R I u h) : ∃ w, SplitAt R I w := by
  obtain ⟨w, i, j, hw, hi, hj, hi', hj', hl⟩ := crossing hR hb he hg
  obtain ⟨px, py⟩ := hw.saturated hi hj hi' hj' hl
  have hs : R (req w i) + R (req (opposite w) i) = I.card := by
    rw [px.eq, py.eq]
    exact hw.sum_blocks hi hj hi' hj' hl
  exact split_of_aligned hb hs (fun _ hk ↦ hw.align hi hj hi' hj' hl hk)

end Rota.Binary
