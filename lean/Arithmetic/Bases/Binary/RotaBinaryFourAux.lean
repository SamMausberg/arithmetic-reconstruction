import Arithmetic.Bases.Binary.RotaBinaryCrossing

/-!
# The four-position obstruction, auxiliary facts

At a word of score one in a four-position gap, each of the three mismatches
is individually blocked. Their tight supports give short rank bounds.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J K : Finset ι}
variable {w v u : Word ι} {a b c k i j x y : ι}

/-- The currently requested item, viewed as a singleton. -/
def req (w : Word ι) (i : ι) : Finset (Side ι) := {(i, w i)}

@[simp] theorem sel_singleton (i : ι) (w : Word ι) : sel {i} w = req w i := by
  simp [sel, req]

theorem req_sub (w : Word ι) (hi : i ∈ I) : req w i ⊆ sel I w :=
  singleton_subset_iff.mpr (mem_sel.mpr ⟨hi, rfl⟩)

omit [DecidableEq ι] in
theorem req_congr (he : w i = v i) : req w i = req v i := by
  simp [req, he]

theorem Valid.req_sum (hR : Valid R I) (hi : i ∈ I) (w : Word ι) :
    I.card ≤ R (req w i) + R (req (opposite w) i) := hR.pair_le hi (w i)

theorem Feas.tight_inter (hf : Feas R I w) (hJ : J ⊆ I) (hK : K ⊆ I)
    (ht : R.Tight (sel J w)) (hu : R.Tight (sel K w)) : R.Tight (sel (J ∩ K) w) := by
  rw [sel_inter]
  exact ht.inter hu (hf.indep.subset (union_subset (sel_mono _ hJ) (sel_mono _ hK)))

theorem Block.alt_le (hb : Block R I w i J) : R (req (opposite w) i) ≤ J.card := by
  have h := hb.spans.le
  rw [hb.tight.eq, card_sel] at h
  exact h

theorem Block.no_span (hb : Block R I w i J) (hf : Feas R I w) (hj : j ∈ I)
    (hn : j ∉ J) : ¬ R.Spans (req (opposite w) i) (req w j) := by
  intro h
  have hh := hb.spans.trans h
  exact hb.tight.blocks hh (by simp [hn])
    (insert_subset (mem_sel.mpr ⟨hj, rfl⟩) (sel_mono w hb.subset)) hf

theorem Block.no_cover (hb : Block R I w i J) (hf : Feas R I w) (hi : i ∈ I)
    (hj : j ∈ I) (hji : j ≠ i) (hr : I.card ≤ R (req (opposite w) i) + 1)
    (hcov : R.Spans (req w j) (req w i)) : False := by
  have he : J = I.erase i := eq_of_subset_of_card_le hb.sub (by
    have := hb.alt_le
    have := card_erase_add_one hi
    omega)
  have hjJ : j ∈ J := he.symm ▸ mem_erase.mpr ⟨hji, hj⟩
  have hsp := hcov.mono (req_sub _ hjJ)
  exact hb.tight.blocks hsp (by simp [hb.notMem])
    (insert_subset (mem_sel.mpr ⟨hi, rfl⟩) (sel_mono w hb.subset)) hf

/-- A convenient enumeration of the four indices of a small restriction. -/
structure Quad (I : Finset ι) (a b c k : ι) : Prop where
  ha : a ∈ I
  hb : b ∈ I
  hc : c ∈ I
  hk : k ∈ I
  ab : a ≠ b
  ac : a ≠ c
  ak : a ≠ k
  bc : b ≠ c
  bk : b ≠ k
  ck : c ≠ k

omit [DecidableEq ι] in
theorem Quad.ba (q : Quad I a b c k) : Quad I b a c k :=
  ⟨q.hb, q.ha, q.hc, q.hk, Ne.symm q.ab, q.bc, q.bk, q.ac, q.ak, q.ck⟩

omit [DecidableEq ι] in
theorem Quad.ca (q : Quad I a b c k) : Quad I c b a k :=
  ⟨q.hc, q.hb, q.ha, q.hk, Ne.symm q.bc, Ne.symm q.ac, q.ck, Ne.symm q.ab, q.bk, q.ak⟩

theorem Quad.eq (q : Quad I a b c k) (h4 : I.card = 4) : {a,b,c,k} = I := by
  apply eq_of_subset_of_card_le
  · exact insert_subset q.ha (insert_subset q.hb (insert_subset q.hc
      (singleton_subset_iff.mpr q.hk)))
  · rw [h4]
    simp [q.ab, q.ac, q.ak, q.bc, q.bk, q.ck]

theorem Quad.cases (q : Quad I a b c k) (h4 : I.card = 4) (hx : x ∈ I) :
    x = a ∨ x = b ∨ x = c ∨ x = k := by
  rw [← q.eq h4] at hx
  simpa using hx

theorem Linked.shift (_hab : Linked R I w a b) (hbk : Linked R I w b k) (hak : a ≠ k) :
    Linked R I (flip (flip w a) b) a k := by
  refine ⟨hak, ?_⟩
  rw [flip_comm (flip w a) b a, flip_flip]
  exact hbk.2

/-- In a four-position low word, a request on an item in two other blocking
supports has rank at most two. Equality forces it to span the fourth item. -/
private theorem two_supports (hw : Low R I u 2 w) (q : Quad I a b c k)
    (hb : w b ≠ u b) (hk : w k ≠ u k)
    (hab : Linked R I w a b) (hak : Linked R I w a k) :
    R (req w a) ≤ 2 ∧ (2 ≤ R (req w a) → R.Spans (req w a) (req w c)) := by
  let B := links R I w b
  let K := links R I w k
  have hB := hw.block q.hb hb
  have hK := hw.block q.hk hk
  have ht : R.Tight (sel (B ∩ K) w) :=
    hw.feas.tight_inter hB.subset hK.subset hB.tight hK.tight
  have hsub : B ∩ K ⊆ {a,c} := by
    intro x hx
    obtain ⟨hxB, hxK⟩ := mem_inter.mp hx
    rcases q.cases hw.even (hB.subset hxB) with rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hB.notMem hxB)
    · simp
    · exact False.elim (hK.notMem hxK)
  have hca : ({a,c} : Finset ι).card = 2 := by simp [q.ac]
  have ha : a ∈ B ∩ K := mem_inter.mpr ⟨mem_links.mpr ⟨q.ha, hab.symm⟩,
    mem_links.mpr ⟨q.ha, hak.symm⟩⟩
  have hle := R.mono (req_sub w ha)
  rw [ht.eq, card_sel] at hle
  refine ⟨hle.trans ((card_le_card hsub).trans_eq hca), fun hr ↦ ?_⟩
  have he : B ∩ K = {a,c} := eq_of_subset_of_card_le hsub (hca.le.trans (hr.trans hle))
  have hc : c ∈ B ∩ K := by rw [he]; simp
  have hrev : R (sel (B ∩ K) w) ≤ R (req w a) := by
    rw [ht.eq, card_sel, he, hca]
    exact hr
  exact ((Rank.Spans.of_subset R (req_sub w ha)).reverse hrev).subset (req_sub w hc)

/-- The preceding bound after changing the two adjacent mismatches. -/
theorem Low.alt_two (hw : Low R I u 2 w) (q : Quad I a b c k)
    (ha : w a ≠ u a) (hb : w b ≠ u b) (hk : w k = u k)
    (hab : Linked R I w a b) (hbk : Linked R I w b k) :
    R (req (opposite w) a) ≤ 2 ∧
      (2 ≤ R (req (opposite w) a) → R.Spans (req (opposite w) a) (req w c)) := by
  have hh := hw.cross q.ha q.hb ha hb hab
  have hb' : flip (flip w a) b b ≠ opposite u b := by
    rw [flip_self, flip_other _ (Ne.symm q.ab), opposite_apply]
    simpa using hb
  have hk' : flip (flip w a) b k ≠ opposite u k := by
    rw [flip_other _ (Ne.symm q.bk), flip_other _ (Ne.symm q.ak), hk]
    simp
  have h := two_supports hh q hb' hk' (hab.return hw.feas) (hab.shift hbk q.ak)
  have hea : flip (flip w a) b a = opposite w a := by rw [flip_other _ q.ab, flip_self]; rfl
  have hec : flip (flip w a) b c = w c := by
    rw [flip_other _ (Ne.symm q.bc), flip_other _ (Ne.symm q.ac)]
  rw [req_congr hea, req_congr hec] at h
  exact h

end Rota.Binary
