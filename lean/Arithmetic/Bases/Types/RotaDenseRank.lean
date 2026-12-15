import Arithmetic.Bases.Types.RotaDenseMixDef

/-! # The projected rank test, exchange, and its loss bound -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α : Type*} [DecidableEq α] {R : Rank α} {n : ℕ} {A B X Y Z : Finset α}

structure Projection (R : Rank α) (n : ℕ) where
  r : Rank α
  q : ℕ
  bound : Bound r q
  full : ∀ B, Basis R n B → r B = q

structure Pick (P : Projection R n) (A : Finset α) where
  D : Finset α
  sub : D ⊆ A
  base : Basis P.r P.q D

lemma spanning (hr : Bound R n) (hX : R.Indep X) (h : X ⊆ A) :
    ∃ Y, X ⊆ Y ∧ Y ⊆ A ∧ R.Indep Y ∧ Y.card = R A := by
  let S := A.powerset.filter fun Y ↦ X ⊆ Y ∧ R.Indep Y
  have hx : X ∈ S := mem_filter.mpr ⟨mem_powerset.mpr h,Subset.rfl,hX⟩
  obtain ⟨Y,hY,hm⟩ := exists_max_image S card ⟨X,hx⟩
  obtain ⟨hya,hxy,hy⟩ := mem_filter.mp hY
  have hs := mem_powerset.mp hya
  refine ⟨Y,hxy,hs,hy,le_antisymm (hy.le.trans (R.mono hs)) ?_⟩
  suffices hsp : R.Spans Y A from hsp.le.trans (hr.cap _)
  apply Rank.Spans.of_forall
  intro x hx
  by_contra he
  have hn : x ∉ Y := fun hx ↦ he (.of_subset R (singleton_subset_iff.mpr hx))
  have ht := hm (insert x Y) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),
    hxy.trans (subset_insert _ _),hy.insert_of_not_spans he⟩)
  rw [card_insert_of_notMem hn] at ht
  omega

lemma Projection.pick (P : Projection R n) (ha : Basis R n A) : Nonempty (Pick P A) := by
  obtain ⟨Y,_,hy,hi,hc⟩ := spanning P.bound P.r.indep_empty (empty_subset A)
  rw [P.full _ ha] at hc
  exact ⟨⟨Y,hy,hc,(P.bound.top _).antisymm (hc.ge.trans hi.le)⟩⟩

variable {P : Projection R n}

def Pick.t (D : Pick P A) := P.r (A \ D.D)

def credit (D X : Finset α) := (X ∩ D).card

lemma credit_le (D : Pick P A) (X : Finset α) : credit D.D X ≤ P.r X := by
  rw [credit,← D.base.subrank P.bound inter_subset_right]
  exact P.r.mono inter_subset_left

lemma credit_split (D : Finset α) (hx : X ⊆ A) :
    credit D (A \ X) + credit D X = credit D A := by
  have he : (A \ X) ∩ D = (A ∩ D) \ (X ∩ D) := by ext; simp; grind
  rw [credit,credit,credit,he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter hx Subset.rfl)

lemma Pick.split (D : Pick P A) (hx : X ⊆ A) :
    credit D.D (A \ X) + credit D.D X = P.q := by
  rw [credit_split _ hx,credit,inter_eq_right.mpr D.sub,D.base.size]

lemma Pick.cover (D : Pick P A) (hx : X ⊆ A) :
    P.r X ≤ credit D.D X + D.t := by
  calc P.r X
    _ ≤ P.r ((X ∩ D.D) ∪ (A \ D.D)) := P.r.mono (by
      intro x h
      by_cases hy : x ∈ D.D
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨h,hy⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx h,hy⟩)))
    _ ≤ _ := (P.r.subadd _ _).trans (Nat.add_le_add_right (P.bound.cap _) _)

lemma Pick.test (D : Pick P A) :
    ∃ T, T ⊆ A \ D.D ∧ T.card = D.t ∧ P.r.Indep T := by
  obtain ⟨T,_,ht,hi,hc⟩ := spanning P.bound P.r.indep_empty (empty_subset (A \ D.D))
  exact ⟨T,ht,hc,hi⟩

lemma Pick.displace (D : Pick P A) (hx : Disjoint X D.D) (hi : P.r.Indep X) :
    ∃ Y, Y ⊆ D.D ∧ Y.card = X.card ∧ P.r.Indep (X ∪ D.D \ Y) := by
  obtain ⟨Z,hxz,hz,hzi,hc⟩ := spanning P.bound hi
    (show X ⊆ X ∪ D.D from subset_union_left)
  have he := (P.bound.top (X ∪ D.D)).antisymm
    (D.base.rank.ge.trans (P.r.mono subset_union_right))
  rw [he] at hc
  have hh : Z \ X ⊆ D.D := by
    intro x h
    exact (mem_union.mp (hz (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  refine ⟨D.D \ (Z \ X),sdiff_subset,?_,hzi.subset ?_⟩
  · have h1 := card_sdiff_add_card_eq_card hh
    have h2 := card_sdiff_add_card_eq_card hxz
    rw [D.base.size] at h1
    omega
  · intro x h
    have hne := disjoint_left.mp hx
    simp only [mem_union,mem_sdiff] at h
    grind

/-- The prescribed-set form of multiple symmetric exchange. -/
lemma exchange (hr : Bound R n) (ha : Basis R n A) (hb : Basis R n B) (hx : X ⊆ A) :
    ∃ Y ⊆ B, Y.card = X.card ∧ Disjoint X (B \ Y) ∧
      Basis R n (X ∪ (B \ Y)) ∧ Basis R n ((A \ X) ∪ Y) := by
  have hm := card_sdiff_add_card_eq_card hx
  rw [ha.size] at hm
  have hcap (J : Finset α) (hj : J ⊆ B) :
      J.card ≤ (R.contract (A \ X)) J + (R.contract X) J := by
    have hs := R.sub ((A \ X) ∪ J) (X ∪ J)
    have h1 := R.mono (show J ⊆ ((A \ X) ∪ J) ∩ (X ∪ J) from
      subset_inter subset_union_right subset_union_right)
    rw [hb.subrank hr hj] at h1
    have h2 := R.mono (show A ⊆ ((A \ X) ∪ J) ∪ (X ∪ J) by
      intro x h
      by_cases he : x ∈ X
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl he)))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,he⟩)))))
    rw [ha.rank] at h2
    have h3 := R.contract_add (A \ X) J
    have h4 := R.contract_add X J
    rw [ha.subrank hr sdiff_subset] at h3
    rw [ha.subrank hr hx] at h4
    omega
  obtain ⟨f,hf,hg⟩ := Rank.partition_two hcap
  let Y := Rank.cell B f true
  have hy : Y ⊆ B := filter_subset _ _
  have he : Rank.cell B f false = B \ Y := by ext; simp [Y]; grind
  rw [he] at hg
  have h1 : Y.card + (A \ X).card ≤ R ((A \ X) ∪ Y) := by
    rw [← R.contract_add,ha.subrank hr sdiff_subset]
    exact Nat.add_le_add_right hf.le _
  have h2 : (B \ Y).card + X.card ≤ R (X ∪ (B \ Y)) := by
    rw [← R.contract_add,ha.subrank hr hx]
    exact Nat.add_le_add_right hg.le _
  have h3 := h1.trans (hr.top _)
  have h4 := h2.trans (hr.top _)
  have h5 := card_sdiff_add_card_eq_card hy
  rw [hb.size] at h5
  have h6 := (hr.cap (X ∪ (B \ Y))).trans (card_union_le _ _)
  have h7 := (hr.cap ((A \ X) ∪ Y)).trans (card_union_le _ _)
  have h8 := card_union_le X (B \ Y)
  have h9 := card_union_le (A \ X) Y
  have h10 := h1.trans (hr.cap _)
  have h11 := h2.trans (hr.cap _)
  exact ⟨Y,hy,by omega,card_union_eq_card_add_card.mp (by omega),
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- For an exchanged column, count credits in its source and destination separately.
The complementary basis bounds the combined credit that can enter the column. -/
lemma exchange_cost (D : Pick P A) (J : Pick P B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hw : Basis R n (X ∪ (B \ Y))) (hw' : Basis R n ((A \ X) ∪ Y))
    (hz : Z ⊆ B \ Y) :
    credit D.D X + credit J.D Z ≤ P.r (X ∪ Z) + 2*(D.t + J.t) := by
  have h1 := (P.r.subadd (A \ X) Y).trans
    (Nat.add_le_add (D.cover sdiff_subset) (J.cover hy))
  rw [P.full _ hw'] at h1
  have h2 : P.q ≤ P.r (X ∪ Z) + (credit J.D ((B \ Y) \ Z) + J.t) := by
    rw [← P.full _ hw]
    have hm : X ∪ (B \ Y) = (X ∪ Z) ∪ ((B \ Y) \ Z) := by
      rw [union_assoc,union_sdiff_of_subset hz]
    rw [hm]
    exact (P.r.subadd _ _).trans (Nat.add_le_add_left (J.cover (sdiff_subset.trans sdiff_subset)) _)
  have h3 := credit_split J.D hz
  have h4 := D.split hx
  have h5 := J.split hy
  omega

end Rota.Dense
