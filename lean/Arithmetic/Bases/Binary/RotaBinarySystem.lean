import Arithmetic.Bases.Binary.RotaBinaryWord

/-!
# Spanning pairs and feasible words

Fixing the side requested at one position uses the one-unit pin operation on
the rank of the side system. Independence is then equivalent to independence of
the remaining requests. In particular every feasible partial word extends.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

/-- All pairs of alternatives span the system. -/
structure Valid {ι : Type*} [DecidableEq ι] (R : Rank (Side ι)) (I : Finset ι) : Prop where
  upper : ∀ A, R A ≤ I.card
  joint : ∀ i ∈ I, R (pair i) = I.card

/-- The doubled representative inequalities. -/
def Balanced {ι : Type*} [DecidableEq ι] (R : Rank (Side ι)) (I : Finset ι) : Prop :=
  ∀ A ⊆ offered I, A.card ≤ 2 * R A

/-- Rado's inequalities for the selected sides. -/
def Feas {ι : Type*} [DecidableEq ι] (R : Rank (Side ι)) (I : Finset ι) (w : Word ι) : Prop :=
  R.Indep (sel I w)

/-- Each orientation has exactly half the total rank. -/
def SplitAt {ι : Type*} [DecidableEq ι] (R : Rank (Side ι)) (I : Finset ι) (w : Word ι) : Prop :=
  2 * R (sel I w) = I.card ∧ 2 * R (sel I (opposite w)) = I.card

variable {ι : Type*} [DecidableEq ι] {R : Rank (Side ι)} {I J : Finset ι} {i j : ι}
variable {u v w : Word ι} {b : Bool}

theorem Feas.indep (h : Feas R I w) : R.Indep (sel I w) := h

theorem Feas.subset (h : Feas R I w) (hJI : J ⊆ I) : Feas R J w :=
  h.indep.subset (sel_mono w hJI)

theorem Feas.congr (h : Feas R I w) (he : ∀ i ∈ I, w i = v i) : Feas R I v := by
  rw [Feas, ← sel_congr he]
  exact h

theorem Feas.le (h : Feas R I w) : I.card ≤ R (sel I w) := by
  simpa using h.indep.le

theorem feas_iff : Feas R I w ↔ ∀ J ⊆ I, J.card ≤ R (sel J w) := by
  refine ⟨fun h _ hs ↦ (h.subset hs).le, ?_⟩
  intro h A hA
  obtain ⟨J, hj, rfl⟩ := subset_sel_iff.mp hA
  rw [card_sel]
  exact h _ hj

theorem Valid.pair_le (hR : Valid R I) (hi : i ∈ I) (b : Bool) :
    I.card ≤ R {(i,b)} + R {(i,!b)} := by
  have h := hR.joint i hi
  rw [pair_eq i b, ← singleton_union] at h
  exact h.symm.le.trans (R.subadd _ _)

theorem Balanced.pos (h : Balanced R I) (hi : i ∈ I) (b : Bool) : 0 < R {(i,b)} := by
  have := h {(i,b)} (singleton_subset_iff.mpr (mem_offered.mpr hi))
  rw [card_singleton] at this
  omega

theorem Feas.pos (h : Feas R I w) (hi : i ∈ I) : 0 < R {(i, w i)} := by
  have := h.indep {(i, w i)} (singleton_subset_iff.mpr (mem_sel.mpr ⟨hi, rfl⟩))
  rw [card_singleton] at this
  exact this

theorem Valid.pin (hR : Valid R I) (hi : i ∈ I) (hp : 0 < R {(i, b)}) :
    Valid (R.pin (i, b) hp) (I.erase i) := by
  have hc := card_erase_add_one hi
  constructor
  · intro A
    rw [Rank.pin_apply]
    have := hR.upper (insert (i, b) A)
    omega
  · intro j hj
    rw [Rank.pin_apply, hR.joint _ (mem_erase.mp hj).2]
    have h := R.mono (subset_insert (i, b) (pair j))
    rw [hR.joint _ (mem_erase.mp hj).2] at h
    have := hR.upper (insert (i, b) (pair j))
    omega

theorem feas_pin_setBit (hi : i ∈ I) (hp : 0 < R {(i,b)}) (w : Word ι) :
    Feas (R.pin (i, b) hp) (I.erase i) w ↔ Feas R I (setBit w i b) := by
  rw [Feas, Feas, sel_setBit hi, Rank.pin_indep_iff hp (by simp)]

theorem feas_pin (hi : i ∈ I) (hp : 0 < R {(i,b)}) (hw : w i = b) :
    Feas (R.pin (i, b) hp) (I.erase i) w ↔ Feas R I w := by
  have he : setBit w i b = w := by
    funext j
    by_cases h : j = i
    · subst j; simp [hw]
    exact setBit_other _ _ h
  rw [feas_pin_setBit hi, he]

/-- Any incomplete independent choice can accept one of the two alternatives
of a spanning pair. -/
theorem Valid.one_more (hR : Valid R I) (hi : i ∈ I)
    {A : Finset (Side ι)} (ha : R.Indep A) (hlt : A.card < I.card) :
    ∃ b, R.Indep (insert (i,b) A) := by
  by_contra! h
  obtain ⟨X, hx, htx, hsx⟩ := ha.blocker (h false)
  obtain ⟨Y, hy, hty, hsy⟩ := ha.blocker (h true)
  have ht := htx.union hty (ha.subset (union_subset hx hy))
  have hs : R.Spans (X ∪ Y) (pair i) := by
    rw [pair, ← singleton_union]
    exact (hsx.mono subset_union_left).union (hsy.mono subset_union_right)
  have hle := hs.le
  rw [ht.eq, hR.joint i hi] at hle
  exact hlt.not_ge (hle.trans (card_le_card (union_subset hx hy)))

theorem Valid.extend {J : Finset ι} {w : Word ι} (hR : Valid R I) (hJI : J ⊆ I) (hj : Feas R J w) :
    ∃ v, Feas R I v ∧ ∀ i ∈ J, v i = w i := by
  by_cases he : J = I
  · subst J; exact ⟨w, hj, fun _ _ ↦ rfl⟩
  have hs := Finset.ssubset_iff_subset_ne.mpr ⟨hJI, he⟩
  obtain ⟨i, hi, hn⟩ := (ssubset_iff_of_subset hJI).mp hs
  obtain ⟨b, hb⟩ := hR.one_more hi hj.indep (by rw [card_sel]; exact card_lt_card hs)
  have hfe : Feas R (insert i J) (setBit w i b) := by
    rw [Feas, sel_setBit (mem_insert_self _ _), erase_insert hn]
    exact hb
  obtain ⟨v, hv, hfix⟩ := hR.extend (insert_subset hi hJI) hfe
  exact ⟨v, hv, fun k hk ↦ (hfix k (mem_insert_of_mem hk)).trans
    (setBit_other _ _ (fun he ↦ hn (he ▸ hk)))⟩
termination_by I.card - J.card
decreasing_by
  have := card_lt_card hs
  rw [card_insert_of_notMem hn]
  omega

/-- Pin every position outside a chosen subdomain to the given feasible word. -/
theorem Valid.minor {R : Rank (Side ι)} {I : Finset ι} (hR : Valid R I) (hw : Feas R I w) (hJI : J ⊆ I) :
    ∃ P : Rank (Side ι), Valid P J ∧ ∀ v : Word ι,
      (∀ i ∈ I, i ∉ J → v i = w i) → (Feas P J v ↔ Feas R I v) := by
  by_cases he : J = I
  · subst J; exact ⟨R, hR, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨i, hi, hn⟩ := (ssubset_iff_of_subset hJI).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hJI, he⟩)
  have hp := hw.pos hi
  have hw' := (feas_pin hi hp rfl).mpr hw
  have hsub : J ⊆ I.erase i := fun k hk ↦ mem_erase.mpr
    ⟨fun he ↦ hn (he ▸ hk), hJI hk⟩
  obtain ⟨P, hP, heq⟩ := (hR.pin hi hp).minor hw' hsub
  refine ⟨P, hP, fun v hv ↦ ?_⟩
  exact (heq v (fun k hk ↦ hv k (mem_erase.mp hk).2)).trans (feas_pin hi hp (hv i hi hn))
termination_by I.card
decreasing_by exact card_lt_card (erase_ssubset hi)

theorem score_restrict (hJI : J ⊆ I) (h : ∀ i ∈ I, i ∉ J → v i = w i) (u : Word ι) :
    score I u v + score J u w = score I u w + score J u v := by
  have hs : ∀ f : Word ι, score I u f = score (I \ J) u f + score J u f := by
    intro f
    simp only [score, card_filter]
    exact (sum_sdiff hJI).symm
  have he := score_congr (I := I \ J) (v := w) (w := v) u
    (fun i hi ↦ h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  rw [hs v, hs w, he]
  omega

end Rota.Binary
