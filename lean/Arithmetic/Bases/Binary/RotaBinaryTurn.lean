import Arithmetic.Bases.Binary.RotaBinaryParity

/-!
# Switching the pinned side in odd rank

Consider a split system after pinning x in one position. We pin its opposite
y instead. In the new rank every pure set keeps its original rank. A request
of original rank at least h + 1 forces a mixed set to have full new rank.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R Q : Rank (Side ι)} {I J : Finset ι}
variable {u v w : Word ι} {i j : ι} {b : Bool} {h : ℕ}

/-- Original rank `R`, switched rank `Q`, and a split at the original pin. -/
structure Turns (R Q : Rank (Side ι)) (I : Finset ι) (i : ι) (b : Bool)
    (h : ℕ) (u : Word ι) : Prop where
  absent : i ∉ I
  height : I.card = 2 * h
  pos : 0 < h
  valid : Valid R (insert i I)
  balance : Balanced R (insert i I)
  split : SplitAt (R.pin (i,b) (balance.pos (mem_insert_self _ _) b)) I u
  qeq : Q = R.pin (i,!b) (balance.pos (mem_insert_self _ _) (!b))

/-- A request of rank strictly greater than half the reduced rank. -/
def Full (R : Rank (Side ι)) (h : ℕ) (w : Word ι) (j : ι) : Prop :=
  h + 1 ≤ R (req w j)

namespace Turns

variable (t : Turns R Q I i b h u)
include t

theorem swap : Turns R Q I i b h (opposite u) :=
  ⟨t.absent, t.height, t.pos, t.valid, t.balance, t.split.swap, t.qeq⟩

theorem old_card : (insert i I).card = 2 * h + 1 := by
  rw [card_insert_of_notMem t.absent, t.height]

theorem pin_valid : Valid (R.pin (i,b) (t.balance.pos (mem_insert_self _ _) b)) I := by
  have hv := t.valid.pin (mem_insert_self _ _) (t.balance.pos (mem_insert_self _ _) b)
  rwa [erase_insert t.absent] at hv

theorem full_of_not (hj : j ∈ I) (hd : w j ≠ v j) (hf : ¬ Full R h v j) :
    Full R h w j := by
  have hh := t.valid.req_sum (mem_insert_of_mem hj) v
  rw [t.old_card, ← req_congr (opp_match_iff.mpr hd)] at hh
  unfold Full at *
  omega

theorem no_drop : ¬ R.Spans (sel I u) {(i,!b)} := by
  intro hy
  have hx := t.balance.pos (mem_insert_self _ _) b
  have hh := (t.split.halves t.height).1
  have hle := Rank.le_pin_add_one hx (sel I u)
  have hsub : insert (i,!b) (sel I u) ⊆ offered (insert i I) :=
    insert_subset (mem_offered.mpr (mem_insert_self _ _))
      ((sel_subset I u).trans (offered_mono (subset_insert i I)))
  have hb := t.balance _ hsub
  rw [card_insert_of_notMem (by simp [t.absent]), card_sel,
    Rank.spans_singleton_iff.mp hy, t.height] at hb
  have hs : R.Spans (sel I u) {(i,b)} := (Rank.pin_drop_iff hx _).mp (by omega)
  have hj := (hs.union hy).le
  rw [singleton_union, ← pair_eq, t.valid.joint i (mem_insert_self _ _), t.old_card] at hj
  have := t.pos
  omega

theorem pure_eq (hJ : J ⊆ I) : Q (sel J u) = R (sel J u) := by
  rw [t.qeq]
  refine le_antisymm (Rank.pin_le _ _) (le_of_not_gt ?_)
  intro hlt
  exact t.no_drop (((Rank.pin_drop_iff _ _).mp hlt).mono (sel_mono u hJ))

theorem pure_bound (hJ : J ⊆ I) (hne : J.Nonempty) : h ≤ Q (sel J u) := by
  rw [t.pure_eq hJ]
  have he := t.split.pure_rank t.pin_valid hJ hne
  rw [(t.split.halves t.height).1] at he
  exact he.ge.trans (Rank.pin_le _ _)

theorem full_spans (hj : j ∈ I) (hf : Full R h w j) : R.Spans (req w j) {(i,b)} := by
  have hp := t.balance.pos (mem_insert_self _ _) b
  have he : R.pin (i,b) hp (req w j) = h := by
    obtain ⟨hx, hy⟩ := t.split.same t.pin_valid hj
    obtain ⟨hl, hr⟩ := t.split.halves t.height
    by_cases hw : w j = u j
    · rw [req_congr hw, hx.eq, hl]
    rw [req_congr (opp_match_iff.mpr hw), hy.eq, hr]
  exact (Rank.pin_drop_iff hp _).mp (by rw [he]; exact hf)

theorem mixed_bound (hJ : J ⊆ I) (hl : ∃ j ∈ J, w j = u j) (hr : ∃ j ∈ J, w j ≠ u j) :
    I.card ≤ Q (sel J w) + 1 := by
  have he := t.split.mixed_rank t.pin_valid hJ hl hr
  rw [t.qeq]
  exact he.ge.trans ((Rank.pin_le _ _).trans (Rank.le_pin_add_one _ _))

theorem mixed_full (hJ : J ⊆ I) (hl : ∃ j ∈ J, w j = u j) (hr : ∃ j ∈ J, w j ≠ u j)
    (hj : j ∈ J) (hf : Full R h w j) : I.card ≤ Q (sel J w) := by
  have hp := t.balance.pos (mem_insert_self _ _) b
  have hs := (t.full_spans (hJ hj) hf).mono (req_sub w hj)
  have hlt := (Rank.pin_drop_iff hp _).mpr hs
  have he := t.split.mixed_rank t.pin_valid hJ hl hr
  rw [t.qeq]
  have := Rank.le_pin_add_one (t.balance.pos (mem_insert_self _ _) (!b)) (sel J w)
  omega

end Turns
end Rota.Binary
