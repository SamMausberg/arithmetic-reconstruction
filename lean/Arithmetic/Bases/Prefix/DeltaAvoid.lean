import Arithmetic.Bases.Prefix.DeltaRank
import Mathlib.Combinatorics.Hall.Finite

/-! Hall's theorem in the form needed for a prescribed set of omitted pairs.
    We detect an obstruction by the rank of the intersection of the forbidden
    flats. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} [Finite α] [Finite β]

omit [Finite α] in
lemma bijOn_of_inj {B : Set α} {X : Set β} {f : α → β}
    (h : B.ncard = X.ncard) (hm : MapsTo f B X) (hi : InjOn f B) : BijOn f B X := by
  have he : f '' B = X :=
    eq_of_subset_of_ncard_le hm.image_subset (by rw [ncard_image_of_injOn hi,h])
  exact he ▸ hi.bijOn_image

/-- If there is no large forbidden rectangle, there is a bijection
    avoiding the indicated sets. The domain and codomain may be subsets. -/
lemma avoid_rectangle {B : Set α} {X : Set β} [Nonempty β] {D : α → Set β}
    (hc : B.ncard = X.ncard)
    (ha : ∀ I ⊆ B, ∀ S ⊆ X, (∀ i ∈ I, S ⊆ D i) → S.ncard + I.ncard ≤ X.ncard) :
    ∃ f, BijOn f B X ∧ ∀ i ∈ B, f i ∉ D i := by
  classical
  let t : B → Finset β := fun i ↦ (Set.toFinite (X \ D i.val)).toFinset
  have hh : ∀ J : Finset B, J.card ≤ (J.biUnion t).card := by
    intro J
    let I := Subtype.val '' (J : Set B)
    let V := (J.biUnion t : Set β)
    have hi : I ⊆ B := by rintro _ ⟨i,_,rfl⟩; exact i.property
    have hv : V ⊆ X := by
      intro y hy
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hy
      exact ((Set.Finite.mem_toFinset _).mp h).1
    have hm : ∀ i ∈ I, X \ V ⊆ D i := by
      rintro _ ⟨i,hi,rfl⟩ y ⟨hy,hn⟩
      by_contra he
      exact hn (Finset.mem_biUnion.mpr ⟨i,hi,(Set.Finite.mem_toFinset _).mpr ⟨hy,he⟩⟩)
    have hl := ha I hi (X \ V) diff_subset hm
    have hd := ncard_diff_add_ncard_of_subset hv
    rw [show I.ncard = J.card by
      rw [show I = _ from rfl,ncard_image_of_injective _ Subtype.val_injective,ncard_coe_finset]] at hl
    rw [show V.ncard = (J.biUnion t).card from ncard_coe_finset _] at hd
    omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let g (i : α) := if hi : i ∈ B then f ⟨i,hi⟩ else Classical.arbitrary β
  have hg (i : α) (hi : i ∈ B) : g i ∈ X \ D i := by
    simp only [g,dif_pos hi]
    exact (Set.Finite.mem_toFinset _).mp (hm ⟨i,hi⟩)
  refine ⟨g,bijOn_of_inj hc (fun i h ↦ (hg i h).1) ?_,fun i h ↦ (hg i h).2⟩
  intro i hi j hj he
  simp only [g,dif_pos hi,dif_pos hj] at he
  exact congrArg Subtype.val (hf he)

namespace Rank
variable (R : Rank α) {X B S I : Set α} {D : α → Set α}

/-- Every nonempty subfamily has a point that belongs to all but one
    of its flats, and lies outside that one. -/
def Witnesses (R : Rank α) (D : α → Set α) (I : Set α) : Prop :=
  ∀ J ⊆ I, J.Nonempty → ∃ i ∈ J, ∃ w, w ∉ R.cl (D i) ∧
    ∀ j ∈ J, j ≠ i → w ∈ R.cl (D j)

lemma witness_rank {S I : Set α} (hw : R.Witnesses D I) (hs : ∀ i ∈ I, S ⊆ R.cl (D i)) :
    R S + I.ncard ≤ R univ := by
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simpa using R.max S
  obtain ⟨i,hi,w,ho,hm⟩ := hw I (Subset.refl _) hn
  have hni : w ∉ R.cl S := fun hh ↦ ho ((R.cl_mono (hs i hi)).trans (R.cl_closed _).subset hh)
  have hle := R.mono (subset_insert w S)
  change R (insert w S) ≠ R S at hni
  have hsub : ∀ j ∈ I \ {i}, insert w S ⊆ R.cl (D j) := by
    rintro j ⟨hj,hji⟩
    exact insert_subset_iff.mpr ⟨hm j hj hji,hs j hj⟩
  have hh := witness_rank (fun J h ↦ hw J (h.trans diff_subset)) hsub
  have hc := ncard_diff_singleton_add_one hi
  omega
termination_by I.ncard
decreasing_by exact ncard_lt_ncard (diff_singleton_ssubset.mpr hi)

lemma avoid [Nonempty α] (hB : R.Base B) (hX : R.Base X)
    (hw : ∀ I ⊂ B, R.Witnesses D I)
    (hn : ¬ ∃ x ∈ X, ∀ i ∈ B, x ∈ R.cl (D i)) :
    ∃ f, BijOn f B X ∧ ∀ i ∈ B, f i ∉ R.cl (D i) := by
  apply avoid_rectangle ((R.base_ncard hB).trans (R.base_ncard hX).symm)
  intro I hi S hS hs
  rcases hi.eq_or_ssubset with rfl | hlt
  · have he : S = ∅ := eq_empty_of_forall_notMem (fun x hx ↦ hn ⟨x,hS hx,fun i hi ↦ hs i hi hx⟩)
    rw [he,ncard_empty,zero_add,R.base_ncard hB,R.base_ncard hX]
  rw [← R.subrank hX.2 hS,R.base_ncard hX]
  exact R.witness_rank (hw _ hlt) hs

lemma avoid_all [Nonempty α] (hB : R.Base B) (hX : R.Base X) (hw : R.Witnesses D B) :
    ∃ f, BijOn f B X ∧ ∀ i ∈ B, f i ∉ R.cl (D i) := by
  apply avoid_rectangle ((R.base_ncard hB).trans (R.base_ncard hX).symm)
  intro I hi S hS hs
  rw [← R.subrank hX.2 hS,R.base_ncard hX]
  exact R.witness_rank (fun J h ↦ hw J (h.trans hi)) hs

/-- A standard support matching of two bases, obtained directly from
    coordinate hyperplanes. -/
theorem match_support [Nonempty α] (hB : R.Base B) (hX : R.Base X) :
    ∃ f, BijOn f B X ∧ ∀ i ∈ B, f i ∉ R.cl (B \ {i}) := by
  apply R.avoid_all hB hX
  intro J hj hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,hi,i,?_,?_⟩
  · intro h
    change R (insert i (B \ {i})) = R (B \ {i}) at h
    rw [insert_diff_singleton,insert_eq_of_mem (hj hi),hB.2,R.subrank hB.2 diff_subset] at h
    have hh := ncard_diff_singleton_add_one (hj hi)
    omega
  · intro j hj' hji
    exact R.subset_cl _ ⟨hj hi,hji.symm⟩

end Rank
end Rota.Delta
