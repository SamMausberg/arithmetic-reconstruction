import Arithmetic.Bases.Binary.RotaBinaryTurn

/-!
# Compatible switches

Each switched system admits all words of at least one adjacent score.
If it misses a middle word then both adjacent scores are available, and
each opposite pair of middle words has a feasible member.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R S Q T : Rank (Side ι)} {I : Finset ι}
variable {u v w z : Word ι} {i j : ι} {b : Bool} {h : ℕ}

namespace Turns

variable (t : Turns R Q I i b h u)
include t

/-- A full request suffices at the middle and one step above it. At the
higher score the request must be among the matching positions. -/
theorem full_feas (hlo : h ≤ score I u w) (hhi : score I u w ≤ h + 1)
    (hj : j ∈ I) (hf : Full R h w j) (hm : score I u w = h ∨ w j = u j) :
    Feas Q I w := by
  rw [feas_iff]
  intro J hJ
  obtain rfl | hne := J.eq_empty_or_nonempty
  · simp
  by_cases hl : ∀ k ∈ J, w k = u k
  · have hle := card_le_score hJ hl
    rw [sel_congr hl]
    by_cases hsmall : J.card ≤ h
    · exact hsmall.trans (t.pure_bound hJ hne)
    have he : J = I.filter (fun k ↦ w k = u k) := eq_of_subset_of_card_le
      (fun k hk ↦ mem_filter.mpr ⟨hJ hk, hl k hk⟩)
      (show score I u w ≤ J.card by omega)
    have hj' : j ∈ J := he.symm ▸ mem_filter.mpr ⟨hj, hm.resolve_left (by omega)⟩
    rw [t.pure_eq hJ, ← sel_congr hl]
    exact (hle.trans hhi).trans (hf.trans (R.mono (req_sub w hj')))
  by_cases hr : ∀ k ∈ J, w k = opposite u k
  · have hle := card_le_score hJ hr
    have := score_add_opposite I u w
    have := t.height
    rw [sel_congr hr]
    exact (show J.card ≤ h by omega).trans (t.swap.pure_bound hJ hne)
  push Not at hl hr
  obtain ⟨k, hk, hn⟩ := hr
  have hm' : ∃ k ∈ J, w k = u k :=
    ⟨k, hk, by_contra fun h ↦ hn (opp_match_iff.mpr h)⟩
  by_cases he : J = I
  · subst J
    exact t.mixed_full hJ hm' hl hj hf
  have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ, he⟩)
  have := t.mixed_bound hJ hm' hl
  omega

theorem middle_pair (he : score I u w = h) :
    Feas Q I w ∨ Feas Q I (opposite w) := by
  have := t.pos
  have := t.height
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < I.card by omega)
  by_cases hf : Full R h w j
  · exact .inl (t.full_feas he.ge (by omega) hj hf (.inl he))
  have hf' : Full R h (opposite w) j := t.full_of_not hj (by simp) hf
  have := score_opposite_add I u w
  exact .inr (t.full_feas (by omega) (by omega) hj hf' (.inl (by omega)))

theorem higher (hn : ¬ Feas Q I z) (hz : score I u z = h)
    (hw : score I u w = h + 1) : Feas Q I w := by
  obtain ⟨j, hj, hm, hd⟩ := score_lt_witness (u := u) (v := z) (w := w) (I := I) (by omega)
  have hnf : ¬ Full R h z j := fun hf ↦ hn (t.full_feas hz.ge (by omega) hj hf (.inl hz))
  have hf : Full R h w j := t.full_of_not hj (fun he ↦ hd (he.symm.trans hm)) hnf
  exact t.full_feas (by omega) hw.le hj hf (.inr hm)

theorem lower (hn : ¬ Feas Q I z) (hz : h ≤ score I u z) (hz' : score I u z ≤ h + 1)
    (hw : score I u w + 1 = h) : Feas Q I w := by
  obtain ⟨j, hj, hm, hd⟩ := score_lt_witness (u := u) (v := w) (w := z) (I := I) (by omega)
  have hnf : ¬ Full R h z j := fun hf ↦ hn (t.full_feas hz hz' hj hf (.inr hm))
  have hf : Full R h w j := t.full_of_not hj (fun he ↦ hd (he.trans hm)) hnf
  have := score_add_opposite I u w
  have := t.height
  exact t.swap.full_feas (by omega) (by omega) hj hf (.inr (opp_match_iff.mpr hd))

theorem either_outside (hw : score I u w = h + 1) :
    Feas Q I w ∨ Feas Q I (opposite w) := by
  by_cases hf : Feas Q I w
  · exact .inl hf
  have := score_opposite_add I u w
  have := t.height
  exact .inr (t.lower hf (by omega) hw.le (by omega))

theorem common_of_all_middle (t' : Turns S T I i b h v) (hg : OddGap I u v)
    (hm : ∀ w, score I u w = h → Feas Q I w) : Common Q T I := by
  obtain ⟨w, hw, hw'⟩ := near_pair t.height hg
  rcases t'.either_outside hw' with hf | hf
  · exact ⟨w, hm w hw, hf⟩
  have := score_opposite_add I u w
  have := t.height
  exact ⟨opposite w, hm _ (by omega), hf⟩

/-- If the two first pins give an odd conflict, switching both pins succeeds. -/
theorem common (t' : Turns S T I i b h v) (hg : OddGap I u v) : Common Q T I := by
  by_cases hm : ∀ z, score I v z = h → Feas T I z
  · exact (t'.common_of_all_middle t hg.swap hm).swap
  push Not at hm
  obtain ⟨z, hz, hn⟩ := hm
  obtain ⟨w, hw, hw'⟩ := near_pair t.height hg
  rcases t.middle_pair hw with hf | hf
  · exact ⟨w, hf, t'.higher hn hz hw'⟩
  have := score_opposite_add I v w
  have := t.height
  exact ⟨opposite w, hf, t'.lower hn hz.ge (by omega) (by omega)⟩

end Turns
end Rota.Binary
