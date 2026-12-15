import Arithmetic.Bases.Prefix.DeltaLines
import Arithmetic.Bases.Prefix.DeltaOrient

/-! A last-row prefix described by its two omissions in the ordinary
    basis. The certificates on complementary coordinate blocks combine
    by submodularity. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B U V X P Q G : Set α} {x : α}
  {ι κ : Type} [Fintype ι] [Fintype κ]

structure LastRows (R : Rank α) (B X : Set α) (ι : Type) [Fintype ι] where
  extra : ι → α
  gap : ι → Set α
  bij : BijOn extra univ X
  sub : ∀ i, gap i ⊆ B
  two : ∀ i, (gap i).ncard = 2
  twice : ∀ b ∈ B, {i | b ∈ gap i}.ncard = 2
  rank : ∀ i, R (insert (extra i) (B \ gap i)) + 1 = R univ
  total : ∀ S, R S ≤ ∑ i, R.over (insert (extra i) (B \ gap i)) S

def Last (R : Rank α) (B X : Set α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nonempty (LastRows R B X ι)

lemma block_gap (hu : U ∪ V = B) (hd : Disjoint U V) (hg : G ⊆ U) (x : α) :
    V ∪ insert x (U \ G) = insert x (B \ G) := by
  rw [← hu]
  ext a
  simp only [mem_union,mem_insert_iff,mem_diff]
  have hh := disjoint_right.mp hd
  grind

lemma Rank.split_lower [Finite α] (hB : R.Base B)
    (hu : U ∪ V = B) (hd : Disjoint U V) (S : Set α) :
    R S ≤ R.over V S + R.over U S := by
  have hc := ncard_union_eq hd
  rw [hu,R.base_ncard hB] at hc
  have hu' := R.subrank hB.2 (show U ⊆ B from subset_union_left.trans hu.subset)
  have hv' := R.subrank hB.2 (show V ⊆ B from subset_union_right.trans hu.subset)
  have h₁ := R.over_add U S
  have h₂ := R.over_add V S
  have hm := R.mono (show S ⊆ (U ∪ S) ∩ (V ∪ S) from
    subset_inter subset_union_right subset_union_right)
  have hm' := R.mono (show B ⊆ (U ∪ S) ∪ (V ∪ S) from hu.symm.subset.trans
    (union_subset_union subset_union_left subset_union_left))
  have hs := R.sub (U ∪ S) (V ∪ S)
  have hr := hB.1
  omega

lemma LastRows.lift_rank (h : LastRows (R.over V) U P ι)
    (hu : U ∪ V = B) (hd : Disjoint U V) (i : ι) :
    R (insert (h.extra i) (B \ h.gap i)) + 1 = R univ := by
  have he := R.over_add V (insert (h.extra i) (U \ h.gap i))
  rw [block_gap hu hd (h.sub i)] at he
  have hh := h.rank i
  have hu' := R.over_univ V
  omega

lemma LastRows.lift_total (h : LastRows (R.over V) U P ι)
    (hu : U ∪ V = B) (hd : Disjoint U V) (S : Set α) :
    R.over V S ≤ ∑ i, R.over (insert (h.extra i) (B \ h.gap i)) S := by
  refine (h.total S).trans_eq (Finset.sum_congr rfl (fun i _ ↦ ?_))
  rw [Rank.over_over,block_gap hu hd (h.sub i)]

omit [Fintype ι] [Fintype κ] in
lemma bij_sum {p : ι → α} {q : κ → α} (hp : BijOn p univ P) (hq : BijOn q univ Q)
    (hv : P ∪ Q = X) (he : Disjoint P Q) : BijOn (Sum.elim p q) univ X := by
  refine ⟨?_,?_,?_⟩
  · rintro (i | j) _
    · exact hv.subset (Or.inl (hp.mapsTo (mem_univ i)))
    · exact hv.subset (Or.inr (hq.mapsTo (mem_univ j)))
  · rintro (i | j) _ (k | l) _ h
    · exact congrArg Sum.inl (hp.injOn (mem_univ _) (mem_univ _) h)
    · exact (disjoint_left.mp he (hp.mapsTo (mem_univ i))
        ((show p i = q l from h) ▸ hq.mapsTo (mem_univ l))).elim
    · exact (disjoint_left.mp he (hp.mapsTo (mem_univ k))
        ((show q j = p k from h) ▸ hq.mapsTo (mem_univ j))).elim
    · exact congrArg Sum.inr (hq.injOn (mem_univ _) (mem_univ _) h)
  · intro x hx
    rcases hv.symm.subset hx with hx | hx
    · obtain ⟨i,_,hi⟩ := hp.surjOn hx
      exact ⟨Sum.inl i,mem_univ _,hi⟩
    · obtain ⟨j,_,hj⟩ := hq.surjOn hx
      exact ⟨Sum.inr j,mem_univ _,hj⟩

lemma Last.join [Finite α] (hB : R.Base B) (hu : U ∪ V = B) (hd : Disjoint U V)
    (hv : P ∪ Q = X) (he : Disjoint P Q)
    (hp : Last (R.over V) U P) (hq : Last (R.over U) V Q) : Last R B X := by
  obtain ⟨ι,hι,⟨p⟩⟩ := hp
  obtain ⟨κ,hκ,⟨q⟩⟩ := hq
  letI : Fintype ι := hι
  letI : Fintype κ := hκ
  have hu' := (union_comm V U).trans hu
  refine ⟨ι ⊕ κ,inferInstance,⟨⟨Sum.elim p.extra q.extra,Sum.elim p.gap q.gap,
    bij_sum p.bij q.bij hv he,?_,?_,?_,?_,?_⟩⟩⟩
  · rintro (i | j)
    · exact (p.sub i).trans (subset_union_left.trans hu.subset)
    · exact (q.sub j).trans (subset_union_right.trans hu.subset)
  · rintro (i | j)
    · exact p.two i
    · exact q.two j
  · intro b hb
    rcases hu.symm.subset hb with hb | hb
    · have h : {i | b ∈ Sum.elim p.gap q.gap i} =
          (Sum.inl : ι → ι ⊕ κ) '' {i | b ∈ p.gap i} := by
        ext i
        cases i with
        | inl i => simp
        | inr j => simp [show b ∉ q.gap j from fun h ↦ disjoint_left.mp hd hb (q.sub j h)]
      rw [h,ncard_image_of_injective _ Sum.inl_injective,p.twice _ hb]
    · have h : {i | b ∈ Sum.elim p.gap q.gap i} =
          (Sum.inr : κ → ι ⊕ κ) '' {j | b ∈ q.gap j} := by
        ext i
        cases i with
        | inl i => simp [show b ∉ p.gap i from fun h ↦ disjoint_right.mp hd hb (p.sub i h)]
        | inr j => simp
      rw [h,ncard_image_of_injective _ Sum.inr_injective,q.twice _ hb]
  · rintro (i | j)
    · exact p.lift_rank hu hd i
    · exact q.lift_rank hu' hd.symm j
  · intro S
    rw [Fintype.sum_sum_type]
    exact (Rank.split_lower hB hu hd S).trans
      (Nat.add_le_add (p.lift_total hu hd S) (q.lift_total hu' hd.symm S))

end Rota.Delta
