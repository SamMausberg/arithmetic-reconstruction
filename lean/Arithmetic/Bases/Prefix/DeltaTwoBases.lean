import Arithmetic.Bases.Prefix.DeltaPartition

/-!
# Propagation of two-element basis exchanges in rank five

Suppose every symmetric two-element exchange forces all disjoint
exchanges in one direction. In rank five it then forces every exchange
in that direction. This proof uses only symmetric partition exchange,
basis extension and closures. Repeated labels in different rows are
allowed.
-/
noncomputable section
open Set
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {E B P D T : Set α}

namespace Rank

/-- Each symmetric exchange enforces all disjoint exchanges in the
    direction that inserts two elements of B into E. -/
def DisjointExchange (R : Rank α) (E B : Set α) : Prop :=
  ∀ L ⊆ B, L.ncard = 2 → ∀ T ⊆ E, T.ncard = 2 →
    R.Base ((E \ T) ∪ L) → R.Base ((B \ L) ∪ T) →
    ∀ P ⊆ B \ L, P.ncard = 2 → ∀ D ⊆ E \ T, D.ncard = 2 →
      R.Base ((E \ D) ∪ P)

/-- Prescribe the exchanged subset of the first basis. -/
lemma symmetric_partition (hB : R.Base B) (hE : R.Base E) (hp : P ⊆ B) :
    ∃ T ⊆ E, T.ncard = P.ncard ∧ R.Base ((E \ T) ∪ P) ∧ R.Base ((B \ P) ∪ T) := by
  obtain ⟨T,V,hu,hd,ht,hv⟩ :=
    partition_exchange hB hE (union_diff_cancel hp) disjoint_sdiff_right
  have hh := hB.complement (union_diff_cancel hp) disjoint_sdiff_right
  have htc := ((R.over (B \ P)).base_ncard ht).trans ((R.over (B \ P)).base_ncard hh).symm
  have hs : T ⊆ E := subset_union_left.trans hu.subset
  have he : E \ T = V := by
    rw [← hu]
    ext x
    simp only [mem_diff,mem_union]
    exact ⟨fun h ↦ h.1.resolve_left h.2,fun h ↦ ⟨Or.inr h,fun a ↦ disjoint_left.mp hd a h⟩⟩
  refine ⟨T,hs,htc,?_,?_⟩
  · apply R.base_of_span
    · rw [he,union_comm,← R.over_add,hv.1,R.over_univ]
    have hc := ncard_diff_add_ncard_of_subset hs
    exact (ncard_union_le _ _).trans (by rw [R.base_ncard hE] at hc; omega)
  apply R.base_of_span
  · rw [← R.over_add,ht.1,R.over_univ]
  have hc := ncard_diff_add_ncard_of_subset hp
  exact (ncard_union_le _ _).trans (by rw [R.base_ncard hB] at hc; omega)

namespace DisjointExchange

variable (h : R.DisjointExchange E B)
include h

/-- A symmetric exchange also forces every exchange keeping the same
    inserted pair and changing at most one removed element. -/
lemma neighbor (hE : R.Base E) (hB : R.Base B) (h5 : E.ncard = 5)
    (hp : P ⊆ B) (hp₂ : P.ncard = 2) (ht : T ⊆ E) (ht₂ : T.ncard = 2)
    (hf : R.Base ((E \ T) ∪ P)) (hg : R.Base ((B \ P) ∪ T))
    (hd : D ⊆ E) (hd₂ : D.ncard = 2) (hint : (D ∩ T).Nonempty) :
    R.Base ((E \ D) ∪ P) := by
  have hr : R univ = 5 := (R.base_ncard hE).symm.trans h5
  have hq : 2 ≤ (E \ (D ∪ T)).ncard := by
    have h₁ := ncard_union_add_ncard_inter D T
    have h₂ := ncard_diff_add_ncard_of_subset (union_subset hd ht)
    have h₃ := (ncard_pos).mpr hint
    omega
  obtain ⟨Q,hQ,hq₂⟩ := exists_subset_card_eq hq
  have hs : Q ⊆ E \ T := hQ.trans (diff_subset_diff_right subset_union_right)
  have hdq : D ⊆ E \ Q := fun d h' ↦ ⟨hd h',fun d' ↦ (hQ d').2 (Or.inl h')⟩
  have hqp : R (Q ∪ P) = 4 := by
    have hm := R.inc_le (union_subset_union hs (Subset.refl P))
    rw [hf.1,hr,R.base_ncard hf,hr] at hm
    have hu := R.cap (Q ∪ P)
    have hn := ncard_union_le Q P
    have hj : Disjoint (E \ T) P := by
      apply disjoint_iff_inter_eq_empty.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      have h₃ := (ncard_pos).mpr (show ((E \ T) ∩ P).Nonempty from ⟨x,hx⟩)
      have h₁ := ncard_union_add_ncard_inter (E \ T) P
      have h₂ := ncard_diff_add_ncard_of_subset ht
      rw [R.base_ncard hf,hr] at h₁
      omega
    rw [ncard_union_eq (hj.mono_left hs)] at hm
    omega
  obtain ⟨i,hi,ho⟩ := R.exists_outside (show R (Q ∪ P) < R B by rw [hB.1,hr,hqp]; decide)
  have hu : i ∈ B \ P := ⟨hi,fun h' ↦ ho (R.subset_cl _ (Or.inr h'))⟩
  let L := (B \ P) \ {i}
  have hl : L ⊆ B \ P := diff_subset
  have hl₂ : L.ncard = 2 := by
    have h₁ := ncard_diff_add_ncard_of_subset hp
    have h₂ : L.ncard + 1 = (B \ P).ncard := ncard_diff_singleton_add_one hu
    rw [R.base_ncard hB,hr] at h₁
    omega
  have hs' : P ⊆ B \ L := fun b hb ↦ ⟨hp hb,fun h' ↦ (hl h').2 hb⟩
  have hf' := h _ hp hp₂ _ ht ht₂ hf hg _ hl hl₂ _ hs hq₂
  have hg' : R.Base ((B \ L) ∪ Q) := by
    have he : B \ L = insert i P := by
      ext x
      simp only [L,mem_diff,mem_singleton_iff,mem_insert_iff]
      by_cases hx : x = i
      · subst x
        simp [hi]
      simp [hx]
      exact ⟨fun h ↦ h.2 h.1,fun h ↦ ⟨hp h,fun _ ↦ h⟩⟩
    apply R.base_of_span
    · rw [he,insert_union,union_comm P,R.grow ho,hqp,hr]
    have hc := ncard_diff_add_ncard_of_subset (hl.trans diff_subset)
    rw [R.base_ncard hB,hr] at hc
    exact (ncard_union_le _ _).trans (by omega)
  exact h _ (hl.trans diff_subset) hl₂ _ (hs.trans diff_subset) hq₂ hf' hg' _ hs' hp₂ _ hdq hd₂


/-- A failed exchange forces the removed pair into the closure of the
    other three labels of B. -/
lemma failed (hE : R.Base E) (hB : R.Base B) (h5 : E.ncard = 5)
    (hp : P ⊆ B) (hp₂ : P.ncard = 2) (hd : D ⊆ E) (hd₂ : D.ncard = 2)
    (hf : ¬ R.Base ((E \ D) ∪ P)) : D ⊆ R.cl (B \ P) := by
  have hr : R univ = 5 := (R.base_ncard hE).symm.trans h5
  obtain ⟨T,ht,htc,hF,hG⟩ := symmetric_partition hB hE hp
  have ht₂ := htc.trans hp₂
  let U := B \ P
  have hu : U.ncard = 3 := by
    have hu' : U.ncard + P.ncard = B.ncard := ncard_diff_add_ncard_of_subset hp
    rw [R.base_ncard hB,hr] at hu'
    omega
  have hu' := (R.subrank hB.2 (show U ⊆ B from diff_subset)).trans hu
  have ht' : (R.over U) T = 2 := by
    have ht' := R.over_add U T
    rw [hG.1,hr,hu'] at ht'
    omega
  intro d hd'
  by_contra ho
  have h₁ : (R.over U) {d} = 1 := by
    have h₁ := R.over_insert U d
    rw [R.grow (show d ∉ R.cl U from ho)] at h₁
    exact Nat.add_right_cancel (h₁.trans (Nat.add_comm _ _))
  obtain ⟨t,ht',hp'⟩ := (R.over U).exists_partner h₁ ht'.ge
  have he : ({d,t} : Set α) ⊆ E := pair_subset_iff.mpr ⟨hd hd',ht ht'⟩
  have hc : ({d,t} : Set α).ncard = 2 := ncard_pair ((R.over U).ind_pair_ne hp')
  have hF' := h.neighbor hE hB h5 hp hp₂ ht ht₂ hF hG he hc
    ⟨t,by simp,ht'⟩
  have hG' : R.Base (U ∪ {d,t}) := by
    apply R.base_of_span
    · rw [← R.over_add,hp',hu',hr]
    exact (ncard_union_le _ _).trans (by rw [hu,hc,hr])
  exact hf (h.neighbor hE hB h5 hp hp₂ he hc hF' hG' hd hd₂ ⟨d,hd',by simp⟩)

lemma all (hE : R.Base E) (hB : R.Base B) (h5 : E.ncard = 5)
    (hp : P ⊆ B) (hp₂ : P.ncard = 2) (hd : D ⊆ E) (hd₂ : D.ncard = 2) :
    R.Base ((E \ D) ∪ P) := by
  by_contra hf
  have hr : R univ = 5 := (R.base_ncard hE).symm.trans h5
  let U := B \ P
  let V := E \ D
  have hu : U.ncard = 3 := by
    have hu' : U.ncard + P.ncard = B.ncard := ncard_diff_add_ncard_of_subset hp
    rw [R.base_ncard hB,hr] at hu'
    omega
  have hv : V.ncard = 3 := by
    have hv' : V.ncard + D.ncard = E.ncard := ncard_diff_add_ncard_of_subset hd
    omega
  have hu' := (R.subrank hB.2 (show U ⊆ B from diff_subset)).trans hu
  have hv' := (R.subrank hE.2 (show V ⊆ E from diff_subset)).trans hv
  have hs : D ⊆ R.cl U := h.failed hE hB h5 hp hp₂ hd hd₂ hf
  have hh (L : Set α) (hl : L ⊆ U) (hl₂ : L.ncard = 2)
      (Q : Set α) (hq : Q ⊆ V) (hq₂ : Q.ncard = 2) : Q ⊆ R.cl (B \ L) := by
    apply h.failed hE hB h5 (hl.trans diff_subset) hl₂ (hq.trans diff_subset) hq₂
    intro hbase
    have h₁ : (V \ Q).ncard = 1 := by
      have hc := ncard_diff_add_ncard_of_subset hq
      omega
    have h₂ : ((E \ Q) ∪ L) ⊆ R.cl U ∪ (V \ Q) := by
      rintro x (⟨he,hn⟩|hx)
      · by_cases hxd : x ∈ D
        · exact Or.inl (hs hxd)
        exact Or.inr ⟨⟨he,hxd⟩,hn⟩
      exact Or.inl (R.subset_cl _ (hl hx))
    have h₃ := (R.mono h₂).trans (R.union_le _ _)
    rw [hbase.1,hr,R.cl_rank,hu'] at h₃
    have h₄ := R.cap (V \ Q)
    omega
  have hcl (L : Set α) (hl : L ⊆ U) (hl₂ : L.ncard = 2) : R.cl V = R.cl (B \ L) := by
    have hc : R (B \ L) = 3 := by
      rw [R.subrank hB.2 diff_subset]
      have hc := ncard_diff_add_ncard_of_subset (hl.trans diff_subset)
      rw [R.base_ncard hB,hr] at hc
      omega
    apply R.cl_eq_of_sub _ (hv'.trans hc.symm)
    intro x hx
    have hm := ncard_diff_singleton_add_one hx
    obtain ⟨y,hy⟩ := (ncard_pos).mp (show 0 < (V \ {x}).ncard by omega)
    exact hh L hl hl₂ {x,y} (pair_subset_iff.mpr ⟨hx,hy.1⟩)
      (ncard_pair (Ne.symm (show y ≠ x from hy.2))) (mem_insert _ _)
  have hb : B ⊆ R.cl V := by
    intro b hb
    obtain ⟨L,hl,hl₂⟩ := exists_subset_card_eq (show 2 ≤ (U \ {b}).ncard by
      by_cases hbu : b ∈ U
      · have := ncard_diff_singleton_add_one hbu
        omega
      rw [diff_singleton_eq_self hbu,hu]
      decide)
    rw [hcl _ (hl.trans diff_subset) hl₂]
    exact R.subset_cl _ ⟨hb,fun h' ↦ (hl h').2 (mem_singleton _)⟩
  have hle := R.mono hb
  rw [R.cl_rank,hv',hB.1,hr] at hle
  omega

end DisjointExchange
end Rank

/-- In rank five the disjoint-exchange implication forces every
    two-element basis exchange in the forward direction. -/
theorem two_bases (hE : R.Base E) (hB : R.Base B) (h5 : E.ncard = 5)
    (h : ∀ L ⊆ B, L.ncard = 2 → ∀ T ⊆ E, T.ncard = 2 →
      R.Base ((E \ T) ∪ L) → R.Base ((B \ L) ∪ T) →
      ∀ P ⊆ B \ L, P.ncard = 2 → ∀ D ⊆ E \ T, D.ncard = 2 →
        R.Base ((E \ D) ∪ P)) :
    ∀ P ⊆ B, P.ncard = 2 → ∀ D ⊆ E, D.ncard = 2 → R.Base ((E \ D) ∪ P) :=
  fun _ hp hp₂ _ hd hd₂ ↦
    (show R.DisjointExchange E B from h).all hE hB h5 hp hp₂ hd hd₂

end Rota.Delta
