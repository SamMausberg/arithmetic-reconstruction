import Arithmetic.Bases.Binary.RotaBinaryMiddle

/-!
# Words of a split system

Each nonempty request for one half spans that whole half. A request meeting
both halves has full rank. Thus the feasible words form a middle sphere.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J : Finset ι}
variable {w u v : Word ι} {i : ι} {h : ℕ}

omit [DecidableEq ι] in
theorem opp_match_iff : w i = opposite u i ↔ w i ≠ u i := by
  rw [opposite_apply]
  cases w i <;> cases u i <;> simp

omit [DecidableEq ι] in
theorem score_opposite_add (I : Finset ι) (u w : Word ι) :
    score I u w + score I u (opposite w) = I.card := by
  rw [score_comm I u w, score_comm I u (opposite w)]
  exact score_add_opposite _ _ _

omit [DecidableEq ι] in
theorem card_le_score (hJI : J ⊆ I) (he : ∀ i ∈ J, w i = u i) :
    J.card ≤ score I u w :=
  card_le_card fun i hi ↦ mem_filter.mpr ⟨hJI hi, he i hi⟩

omit [DecidableEq ι] in
theorem score_lt_witness (hlt : score I u v < score I u w) :
    ∃ i ∈ I, w i = u i ∧ v i ≠ u i := by
  by_contra! hn
  exact hlt.not_ge (card_le_card (fun i hi ↦
    mem_filter.mpr ⟨(mem_filter.mp hi).1, hn i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩))

theorem SplitAt.swap (hs : SplitAt R I u) : SplitAt R I (opposite u) :=
  ⟨hs.2, by simpa using hs.1⟩

theorem SplitAt.halves (hs : SplitAt R I u) (he : I.card = 2 * h) :
    R (sel I u) = h ∧ R (sel I (opposite u)) = h := by
  unfold SplitAt at hs
  omega

theorem SplitAt.sum (hs : SplitAt R I u) :
    R (sel I u) + R (sel I (opposite u)) = I.card := by
  unfold SplitAt at hs
  omega

theorem SplitAt.same (hs : SplitAt R I u) (hv : Valid R I) (hi : i ∈ I) :
    R.Same (req u i) (sel I u) ∧ R.Same (req (opposite u) i) (sel I (opposite u)) :=
  hv.saturated hi hs.sum (Rank.Spans.of_subset R (req_sub u hi))
    (Rank.Spans.of_subset R (req_sub (opposite u) hi))

theorem SplitAt.pure_rank (hs : SplitAt R I u) (hv : Valid R I)
    (hJ : J ⊆ I) (hne : J.Nonempty) : R (sel J u) = R (sel I u) := by
  obtain ⟨i, hi⟩ := hne
  have he := (hs.same hv (hJ hi)).1.eq
  exact le_antisymm (R.mono (sel_mono u hJ)) (he.ge.trans (R.mono (req_sub u hi)))

theorem SplitAt.mixed_rank (hs : SplitAt R I u) (hv : Valid R I) (hJ : J ⊆ I)
    (hl : ∃ i ∈ J, w i = u i) (hr : ∃ j ∈ J, w j ≠ u j) : R (sel J w) = I.card := by
  obtain ⟨i, hi, he⟩ := hl
  obtain ⟨j, hj, hn⟩ := hr
  have hl' : R.Spans (sel J w) (sel I u) := by
    apply (hs.same hv (hJ hi)).1.1.mono
    rw [← req_congr he]
    exact req_sub _ hi
  have hr' : R.Spans (sel J w) (sel I (opposite u)) := by
    apply (hs.same hv (hJ hj)).2.1.mono
    rw [← req_congr (opp_match_iff.mpr hn)]
    exact req_sub _ hj
  have hpair : pair i ⊆ sel I u ∪ sel I (opposite u) := by
    rw [sel_opposite_union]
    rintro ⟨k,b⟩ hk
    exact mem_offered.mpr ((mem_pair.mp hk).symm ▸ hJ hi)
  have hle := ((hl'.union hr').subset hpair).le
  rw [hv.joint i (hJ hi)] at hle
  exact le_antisymm (hv.upper _) hle

theorem Feas.score_le (hw : Feas R I w) (u : Word ι) : score I u w ≤ R (sel I u) := by
  let J := I.filter (fun i ↦ w i = u i)
  have hsub : J ⊆ I := filter_subset _ _
  have hh := (hw.subset hsub).le
  have he : ∀ i ∈ J, w i = u i := fun _ hi ↦ (mem_filter.mp hi).2
  rw [sel_congr he] at hh
  exact hh.trans (R.mono (sel_mono _ hsub))

theorem SplitAt.feas_iff (hs : SplitAt R I u) (hv : Valid R I) :
    Feas R I w ↔ 2 * score I u w = I.card := by
  constructor
  · intro hf
    have := hf.score_le u
    have := hf.score_le (opposite u)
    have := score_add_opposite I u w
    unfold SplitAt at hs
    omega
  · intro he
    rw [Rota.Binary.feas_iff]
    intro J hJ
    obtain rfl | hne := J.eq_empty_or_nonempty
    · simp
    by_cases hl : ∀ i ∈ J, w i = u i
    · rw [sel_congr hl, hs.pure_rank hv hJ hne]
      have := card_le_score hJ hl
      have := hs.1
      omega
    by_cases hr : ∀ i ∈ J, w i = opposite u i
    · rw [sel_congr hr, hs.swap.pure_rank hv hJ hne]
      have := card_le_score hJ hr
      have := hs.2
      have := score_add_opposite I u w
      omega
    push Not at hl hr
    obtain ⟨i, hi, hn⟩ := hr
    have hm : w i = u i := by_contra fun h ↦ hn (opp_match_iff.mpr h)
    rw [hs.mixed_rank hv hJ ⟨i, hi, hm⟩ hl]
    exact card_le_card hJ

end Rota.Binary
