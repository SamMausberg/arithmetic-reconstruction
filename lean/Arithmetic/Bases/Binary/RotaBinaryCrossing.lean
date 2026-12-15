import Arithmetic.Bases.Binary.RotaBinaryBlock

/-!
# Crossing a missing middle weight

Partition all the requested sides of a fixed orientation into two independent
parts. The larger one extends to a word at or above half weight. The same
argument for the opposite orientation gives the other side of a possible gap.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J : Finset ι}
variable {w v u : Word ι} {i j : ι} {h : ℕ}

/-- The rank on positions induced by the side requests of one word. -/
def Rank.onWord (R : Rank (Side ι)) (w : Word ι) : Rank ι :=
  R.expand fun i ↦ {(i,w i)}

theorem Rank.onWord_apply (R : Rank (Side ι)) (w : Word ι) (J : Finset ι) :
    R.onWord w J = R (sel J w) := by
  rw [onWord, expand_apply, biUnion_singleton]
  rfl

theorem Rank.onWord_indep : (R.onWord w).Indep I ↔ Feas R I w := by
  simp only [feas_iff, Rank.Indep, Rank.onWord_apply]

omit [DecidableEq ι] in
theorem bool_cells (I : Finset ι) (f : ι → Bool) :
    (Rank.cell I f true).card + (Rank.cell I f false).card = I.card := by
  simpa [Rank.cell] using (filter_card_add_filter_neg_card_eq_card (s := I) (fun i ↦ f i = true))

theorem Valid.high_score (hR : Valid R I) (hb : Balanced R I) (u : Word ι) :
    ∃ w, Feas R I w ∧ I.card ≤ 2 * score I u w := by
  have hc : ∀ J ⊆ I, J.card ≤ R.onWord u J + R.onWord u J := by
    intro J hJ
    have hh := hb _ ((sel_subset J u).trans (offered_mono hJ))
    rw [card_sel] at hh
    rw [Rank.onWord_apply]
    omega
  obtain ⟨f, hf, hg⟩ := Rank.partition_two hc
  have hx : ∃ J ⊆ I, Feas R J u ∧ I.card ≤ 2 * J.card := by
    have he := bool_cells I f
    by_cases ht : I.card ≤ 2 * (Rank.cell I f true).card
    · exact ⟨_, filter_subset _ _, Rank.onWord_indep.mp hf, ht⟩
    exact ⟨Rank.cell I f false, filter_subset _ _, Rank.onWord_indep.mp hg, by omega⟩
  obtain ⟨J, hJ, hj, hjl⟩ := hx
  obtain ⟨w, hw, he⟩ := hR.extend hJ hj
  refine ⟨w, hw, hjl.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  exact fun i hi ↦ mem_filter.mpr ⟨hJ hi, he i hi⟩

def Avoids (R : Rank (Side ι)) (I : Finset ι) (u : Word ι) (h : ℕ) : Prop :=
  ∀ w, Feas R I w → score I u w ≠ h

/-- A feasible word just below the forbidden middle layer. -/
structure Low (R : Rank (Side ι)) (I : Finset ι) (u : Word ι) (h : ℕ) (w : Word ι) : Prop where
  valid : Valid R I
  even : I.card = 2 * h
  avoids : Avoids R I u h
  feas : Feas R I w
  near : score I u w + 1 = h

theorem Low.blocked (hw : Low R I u h w) (hi : i ∈ I) (hz : w i ≠ u i) :
    ¬ Feas R I (flip w i) :=
  fun hf ↦ hw.avoids _ hf ((score_flip_up hi hz).trans hw.near)

theorem Low.block (hw : Low R I u h w) (hi : i ∈ I) (hz : w i ≠ u i) :
    Block R I w i (links R I w i) :=
  hw.valid.block_links hw.feas hi (hw.blocked hi hz)

theorem Low.cover (hw : Low R I u h w) (hi : i ∈ I) (hj : j ∈ I)
    (hz : w i ≠ u i) (hz' : w j ≠ u j) (hl : Linked R I w i j) :
    links R I w i ∪ links R I w j = I :=
  hw.valid.links_cover hw.feas hi hj hl (hw.blocked hi hz) (hw.blocked hj hz')

theorem Low.cross (hw : Low R I u h w) (hi : i ∈ I) (hj : j ∈ I)
    (hz : w i ≠ u i) (hz' : w j ≠ u j) (hl : Linked R I w i j) :
    Low R I (opposite u) h (flip (flip w i) j) := by
  have hv := hl.2
  refine ⟨hw.valid, hw.even, ?_, hv, ?_⟩
  · intro v hf
    have hq := hw.avoids v hf
    have := score_add_opposite I u v
    have := hw.even
    omega
  · have hu := score_flip_up hi hz
    have hv' := score_flip_up hj (show flip w i j ≠ u j by
      rw [flip_other _ (Ne.symm hl.1)]; exact hz')
    have := score_add_opposite I u (flip (flip w i) j)
    have := hw.even
    have := hw.near
    omega

theorem score_flip_le (hi : i ∈ I) (u w : Word ι) :
    score I u (flip w i) ≤ score I u w + 1 := by
  by_cases he : w i = u i
  · have := score_flip_down hi he; omega
  exact (score_flip_up hi he).le

private theorem cross_aux {w : Word ι} (hR : Valid R I) (he : I.card = 2 * h)
    (hg : Avoids R I u h) (hw : Feas R I w) (hlo : score I u w < h)
    (hv : Feas R I v) (hhi : h < score I u v) :
    ∃ w i j, Low R I u h w ∧ i ∈ I ∧ j ∈ I ∧ w i ≠ u i ∧ w j ≠ u j ∧ Linked R I w i j := by
  have hex : ∃ i ∈ I, v i ≠ w i := by
    by_contra! ha
    have := score_congr u ha
    omega
  obtain ⟨i, hi, hvi⟩ := hex
  have hstep := score_flip_up hi (Ne.symm hvi)
  by_cases hf : Feas R I (flip w i)
  · have hle := score_flip_le hi u w
    have hn := hg _ hf
    exact cross_aux hR he hg hf (by omega) hv hhi
  obtain ⟨j, hj, hvj, hl⟩ := hR.toward hw hv hi hvi hf
  have hstep' := score_flip_up hj (show flip w i j ≠ v j by
    rw [flip_other _ (Ne.symm hl.1)]; exact Ne.symm hvj)
  by_cases hlt : score I u (flip (flip w i) j) < h
  · exact cross_aux hR he hg hl.2 hlt hv hhi
  have hn := hg _ hl.2
  have hle := score_flip_le hi u w
  have hle' := score_flip_le hj u (flip w i)
  have hz : w i ≠ u i := by
    intro hwi
    have := score_flip_down hi hwi
    omega
  have hz' : w j ≠ u j := by
    intro hwj
    have := score_flip_down hj (show flip w i j = u j by
      rw [flip_other _ (Ne.symm hl.1)]; exact hwj)
    omega
  exact ⟨w, i, j, ⟨hR, he, hg, hw, by omega⟩, hi, hj, hz, hz', hl⟩
termination_by I.card - score I v w
decreasing_by
  · have := score_le I v (flip w i); omega
  · have := score_le I v (flip (flip w i) j); omega

theorem crossing (hR : Valid R I) (hb : Balanced R I) (he : I.card = 2 * h)
    (hg : Avoids R I u h) :
    ∃ w i j, Low R I u h w ∧ i ∈ I ∧ j ∈ I ∧ w i ≠ u i ∧ w j ≠ u j ∧ Linked R I w i j := by
  obtain ⟨v, hv, hhi⟩ := hR.high_score hb u
  obtain ⟨w, hw, hlo⟩ := hR.high_score hb (opposite u)
  have := score_add_opposite I u w
  have := hg _ hw
  have := hg _ hv
  exact cross_aux hR he hg hw (by omega) hv (by omega)

end Rota.Binary
