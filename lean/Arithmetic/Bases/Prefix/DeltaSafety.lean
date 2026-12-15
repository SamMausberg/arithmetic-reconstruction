import Arithmetic.Bases.Prefix.DeltaCoordinates

/-! Aggregation of the column ranks under two local tests on the cyclic
    order. Construction of orders satisfying the tests is separate. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {n : ℕ} {R : Rank α} {B C Z S : Set α}
  {t : ZMod n → α} {f : α → α} {i j : ZMod n}

/-- The two tests on consecutive triples. -/
structure Tests (R : Rank α) (B : Set α) (t : ZMod n → α) (f : α → α) : Prop where
  separated : ∃ i j, R.Good B f (t i) (t (i+1)) (t (i+2)) ∧
    R.Good B f (t j) (t (j+1)) (t (j+2)) ∧ Disjoint ({i,i+1} : Set (ZMod n)) {j,j+1}
  avoids : ∀ b ∈ B, ∃ i, R.Good B f (t i) (t (i+1)) (t (i+2)) ∧ b ∉ window t i

/-- A column of n−2 labels consisting of ordinary entries and one
    exceptional label. -/
def prefColumn (B : Set α) (t : ZMod n → α) (f : α → α) (i : ZMod n) :=
  insert (f (t i)) (B \ window t i)

def obstructed (R : Rank α) (B : Set α) (t : ZMod n → α) (f : α → α) (S : Set α) :=
  {i | R.Blocked B (window t i) S (f (t i))}

variable [Finite α]

def available (R : Rank α) (B : Set α) (t : ZMod n → α) (f : α → α) (S : Set α) :=
  t ⁻¹' (R.res S B).live \ obstructed R B t f S

lemma prefColumn_rank (hn : 5 ≤ n) (hB : R.Base B) (ht : BijOn t univ B)
    (hf : Matched R B Z f) (i : ZMod n) :
    R (prefColumn B t f i) + 2 = R univ ∧
      R (prefColumn B t f i) = (prefColumn B t f i).ncard := by
  have hx : R.Hits B (f (t i)) (t i) := hf.2 _ (ht.mapsTo (mem_univ _))
  have hg := hx.mono (show t i ∈ window t i from mem_insert _ _)
  have hm : f (t i) ∉ B \ window t i := fun h ↦ hg (R.subset_cl _ h)
  have hc := ncard_diff_add_ncard_of_subset (window_subset ht i)
  rw [window_card hn ht,R.base_ncard hB] at hc
  unfold prefColumn
  rw [R.grow hg,R.subrank hB.2 diff_subset,ncard_insert_of_notMem hm]
  exact ⟨by omega,rfl⟩

lemma available_count [NeZero n] (hB : R.Base B) (ht : BijOn t univ B)
    (hf : Matched R B Z f) (S : Set α) :
    (available R B t f S).ncard + (obstructed R B t f S).ncard = (R.res S B).live.ncard := by
  have hs : obstructed R B t f S ⊆ t ⁻¹' (R.res S B).live := by
    intro i hi
    exact Rank.Blocked.nonloop hi hB (window_subset ht i) (mem_insert _ _)
      (hf.2 _ (ht.mapsTo (mem_univ _)))
  have hr : range t = B := by simpa using ht.image_eq
  have he := image_preimage_eq_of_subset
    ((R.res_live_subset S B).trans hr.symm.subset)
  rw [available,ncard_diff_add_ncard_of_subset hs,
    ← ncard_image_of_injOn (ht.injOn.mono (subset_univ _)),he]

lemma active_window (hB : R.Base B) (ht : BijOn t univ B) (hf : Matched R B Z f)
    (hc : C ⊆ (R.res S B).live) (hr : R.res S B C = 1)
    (hw : window t i ⊆ C) (hg : R.Good B f (t i) (t (i+1)) (t (i+2))) :
    ∃ j ∈ ({i,i+1} : Set (ZMod n)), j ∈ available R B t f S := by
  have hl : t i ∈ (R.res S B).live := hc (hw (by simp [window]))
  have hl' : t (i+1) ∈ (R.res S B).live := hc (hw (by simp [window]))
  by_cases hi : i ∈ obstructed R B t f S
  · refine ⟨i+1,by simp,hl',?_⟩
    intro hi'
    have hh : {t (i+1),t (i+2)} ⊆ window t (i+1) := by
      rw [window,add_assoc,one_add_one_eq_two]
      exact pair_subset_iff.mpr ⟨by simp,by simp⟩
    exact hg.free hB hc hr hw (hf.2 _ (ht.mapsTo (mem_univ _)))
      (hf.2 _ (ht.mapsTo (mem_univ _))) hi (Rank.Blocked.mono hi' hh)
  · exact ⟨i,by simp,hl,hi⟩

variable [NeZero n]

omit [Finite α] [NeZero n] in
lemma coord_card (ht : BijOn t univ B) : B.ncard = n := by
  rw [← ht.image_eq,ncard_image_of_injOn ht.injOn,ncard_univ,Nat.card_zmod]

lemma Tests.allowance (h : Tests R B t f) (hB : R.Base B) (ht : BijOn t univ B)
    (hf : Matched R B Z f) (hc : C ⊆ (R.res S B).live) (hr : R.res S B C = 1)
    (hl : n ≤ C.ncard+1) : C.ncard+2 ≤ n+(available R B t f S).ncard := by
  have hs := hc.trans (R.res_live_subset _ _)
  have hcard := coord_card ht
  by_cases he : C = B
  · obtain ⟨i,j,hi,hj,hd⟩ := h.separated
    subst C
    obtain ⟨k,hk,hk'⟩ := active_window hB ht hf hc hr (window_subset ht i) hi
    obtain ⟨l,hl,hl'⟩ := active_window hB ht hf hc hr (window_subset ht j) hj
    have hn : k ≠ l := by rintro rfl; exact disjoint_left.mp hd hk hl
    have h₂ : 1 < (available R B t f S).ncard :=
      (one_lt_ncard).mpr ⟨k,hk',l,hl',hn⟩
    omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp (fun h ↦ he (hs.antisymm h))
  have h₁ := ncard_diff_singleton_add_one hb
  have he' : C = B \ {b} := eq_of_subset_of_ncard_le
    (fun a ha ↦ ⟨hs ha,fun h ↦ hb' ((mem_singleton_iff.mp h) ▸ ha)⟩) (by omega)
  obtain ⟨i,hi,hi'⟩ := h.avoids b hb
  have hw : window t i ⊆ C := by
    rw [he']
    exact fun a ha ↦ ⟨window_subset ht i ha,fun h ↦ hi' ((mem_singleton_iff.mp h) ▸ ha)⟩
  obtain ⟨j,_,hj⟩ := active_window hB ht hf hc hr hw hi
  have hpos : 0 < (available R B t f S).ncard := (ncard_pos).mpr ⟨j,hj⟩
  rw [he']
  omega

omit [NeZero n] in
lemma prefColumn_add (hB : R.Base B) (ht : BijOn t univ B) (hf : Matched R B Z f)
    (S : Set α) (i : ZMod n) :
    R.over (prefColumn B t f i) S + event (i ∈ obstructed R B t f S) = R.res S B (window t i) := by
  have hx : R.Hits B (f (t i)) (t i) := hf.2 _ (ht.mapsTo (mem_univ _))
  have hg := R.grow (hx.mono (show t i ∈ window t i from mem_insert _ _))
  have h₁ := R.over_add (prefColumn B t f i) S
  have h₂ := R.over_add (B \ window t i) S
  rw [prefColumn,insert_union,hg] at h₁
  rw [Rank.projection hB _ (window_subset ht i),event,prefColumn]
  split
  · rename_i hh
    change R (insert (f (t i)) ((B \ window t i) ∪ S)) = R ((B \ window t i) ∪ S) at hh
    omega
  · rename_i hh
    have h₃ := R.grow (show f (t i) ∉ R.cl ((B \ window t i) ∪ S) from hh)
    omega

/-- Under the two local tests the column contractions have the universal
    aggregate rank bound. -/
theorem Tests.aggregate (h : Tests R B t f) (hn : 5 ≤ n) (hB : R.Base B)
    (ht : BijOn t univ B) (hf : Matched R B Z f) (S : Set α) :
    2 * R S ≤ ∑ i, R.over (prefColumn B t f i) S := by
  have hl := (R.res S B).load (window_spread ht) (R.res_live_subset _ _) (coord_card ht)
    hn (ZMod.card n) (window_subset ht) (window_card hn ht) (available R B t f S).ncard
    (fun _ hc hr hs ↦ h.allowance hB ht hf hc hr hs)
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ prefColumn_add hB ht hf S i)
  rw [Finset.sum_add_distrib,event_sum,setOf_mem_eq] at he
  have hm := available_count hB ht hf S
  rw [R.res_rank hB] at hl
  omega

end Rota.Delta
