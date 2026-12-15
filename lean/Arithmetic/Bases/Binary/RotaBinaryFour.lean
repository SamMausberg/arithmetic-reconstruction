import Arithmetic.Bases.Binary.RotaBinaryFourAux

/-!
# Four-position exclusion

A feasible word just below a missing middle layer cannot have a matching bit
linked to both ends of an edge between mismatches. The proof uses only the
ranks of requested sets, with no assumptions about their being disjoint.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J K : Finset ι}
variable {w u : Word ι} {a b c k i : ι}

private theorem req_le (ht : R.Tight (sel J w)) (hi : i ∈ J) (hsub : J ⊆ K) :
    R (req w i) ≤ K.card := by
  have h := R.mono (req_sub w hi)
  rw [ht.eq, card_sel] at h
  exact h.trans (card_le_card hsub)

private theorem spans_of_tight (ht : R.Tight (sel J w)) (hc : c ∈ J) (hk : k ∈ J)
    (hr : J.card ≤ R (req w c)) : R.Spans (req w c) (req w k) := by
  have he : R (sel J w) ≤ R (req w c) := by rw [ht.eq, card_sel]; exact hr
  exact ((Rank.Spans.of_subset R (req_sub w hc)).reverse he).subset (req_sub w hk)

private theorem four_aux (hw : Low R I u 2 w) (q : Quad I a b c k)
    (ha : w a ≠ u a) (hb : w b ≠ u b) (hc : w c ≠ u c) (hk : w k = u k)
    (hab : Linked R I w a b) (hak : Linked R I w a k)
    (hbk : Linked R I w b k) (hcb : Linked R I w c b) : False := by
  let A := links R I w a
  let B := links R I w b
  let C := links R I w c
  have hA : Block R I w a A := hw.block q.ha ha
  have hB : Block R I w b B := hw.block q.hb hb
  have hC : Block R I w c C := hw.block q.hc hc
  have hka : k ∈ A := mem_links.mpr ⟨q.hk, hak⟩
  have hkb : k ∈ B := mem_links.mpr ⟨q.hk, hbk⟩
  have hbc : b ∈ C := mem_links.mpr ⟨q.hb, hcb⟩
  have hcb' : c ∈ B := mem_links.mpr ⟨q.hc, hcb.symm⟩
  have h4 : I.card = 4 := hw.even
  have hkc : k ∈ C := by
    by_contra hn
    by_cases hac : a ∈ C
    · have hab' : a ∈ B := mem_links.mpr ⟨q.ha, hab.symm⟩
      have hsub : B ∩ C ⊆ {a} := by
        intro x hx
        obtain ⟨hxB, hxC⟩ := mem_inter.mp hx
        rcases q.cases h4 (hB.subset hxB) with rfl | rfl | rfl | rfl
        · simp
        · exact (hB.notMem hxB).elim
        · exact (hC.notMem hxC).elim
        · exact (hn hxC).elim
      have ht := hw.feas.tight_inter hB.subset hC.subset hB.tight hC.tight
      have hle := req_le ht (mem_inter.mpr ⟨hab', hac⟩) hsub
      rw [card_singleton] at hle
      have := (hw.alt_two q ha hb hk hab hbk).1
      have := hw.valid.req_sum q.ha w
      omega
    · have hsub : C ⊆ {b} := by
        intro x hx
        rcases q.cases h4 (hC.subset hx) with rfl | rfl | rfl | rfl
        · exact (hac hx).elim
        · simp
        · exact (hC.notMem hx).elim
        · exact (hn hx).elim
      have hle := req_le hC.tight hbc hsub
      rw [card_singleton] at hle
      have := (hw.alt_two q.ba hb ha hk hab.symm hak).1
      have := hw.valid.req_sum q.hb w
      omega
  have htAB := hw.feas.tight_inter hA.subset hB.subset hA.tight hB.tight
  have hsAB : A ∩ B ⊆ {c,k} := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    rcases q.cases h4 (hA.subset hxA) with rfl | rfl | rfl | rfl
    · exact (hA.notMem hxA).elim
    · exact (hB.notMem hxB).elim
    · simp
    · simp
  have hrk : R (req w k) ≤ 1 := by
    have hsub : A ∩ B ∩ C ⊆ {k} := by
      intro x hx
      obtain ⟨hxAB, hxC⟩ := mem_inter.mp hx
      exact (mem_insert.mp (hsAB hxAB)).resolve_left (fun he ↦ hC.notMem (he ▸ hxC))
    have ht := hw.feas.tight_inter (inter_subset_left.trans hA.subset) hC.subset
      htAB hC.tight
    have hle := req_le ht (mem_inter.mpr ⟨mem_inter.mpr ⟨hka, hkb⟩, hkc⟩) hsub
    rwa [card_singleton] at hle
  have hcov : R.Spans (req w c) (req w k) := by
    have hh := hw.alt_two q.ca hc hb hk hcb hbk
    have hsum := hw.valid.req_sum q.hc w
    by_cases hac : c ∈ A
    · have hle := card_le_card hsAB
      have he : ({c,k} : Finset ι).card = 2 := by simp [q.ck]
      have := hh.1
      exact spans_of_tight htAB (mem_inter.mpr ⟨hac, hcb'⟩)
        (mem_inter.mpr ⟨hka, hkb⟩) (by omega)
    · have hac' : a ∉ C := by
        intro h
        exact hac (mem_links.mpr ⟨q.hc, (mem_links.mp h).2.symm⟩)
      have hlt : R (req (opposite w) c) < 2 :=
        lt_of_not_ge fun h ↦ hC.no_span hw.feas q.ha hac' (hh.2 h)
      have hle := card_le_card hB.sub
      have := card_erase_add_one q.hb
      exact spans_of_tight hB.tight hcb' hkb (by omega)
  have high := hw.cross q.ha q.hb ha hb hab
  have hec : flip (flip w a) b c = w c := by
    rw [flip_other _ (Ne.symm q.bc), flip_other _ (Ne.symm q.ac)]
  have hek : flip (flip w a) b k = w k := by
    rw [flip_other _ (Ne.symm q.bk), flip_other _ (Ne.symm q.ak)]
  have hkn : flip (flip w a) b k ≠ opposite u k := by rw [hek, hk]; simp
  refine (high.block q.hk hkn).no_cover high.feas q.hk q.hc q.ck ?_ ?_
  · have he : opposite (flip (flip w a) b) k = opposite w k := by simp [hek]
    rw [req_congr he]
    have := hw.valid.req_sum q.hk w
    omega
  · rwa [req_congr hec, req_congr hek]

theorem Low.four (hw : Low R I u 2 w) (q : Quad I a b c k)
    (ha : w a ≠ u a) (hb : w b ≠ u b) (hc : w c ≠ u c) (hk : w k = u k)
    (hab : Linked R I w a b) (hak : Linked R I w a k) (hbk : Linked R I w b k) : False := by
  have hh := hw.cover q.ha q.hb ha hb hab
  have hcm : c ∈ links R I w a ∪ links R I w b := hh.symm ▸ q.hc
  rcases mem_union.mp hcm with hca | hcb
  · exact four_aux hw q.ba hb ha hc hk hab.symm hbk hak (mem_links.mp hca).2.symm
  · exact four_aux hw q ha hb hc hk hab hak hbk (mem_links.mp hcb).2.symm

end Rota.Binary
