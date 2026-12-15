import Arithmetic.Bases.Prefix.DeltaAvoid

/-! A connected cycle of omitted pairs. A proper subset of the edges
    always has an outgoing edge, whose head gives the required witness. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B I X Y A U : Set α}
  {σ x : α → α} {D : α → Set α} {i a b : α}

namespace Rank

lemma grow (R : Rank α) (h : a ∉ R.cl A) : R (insert a A) = R A + 1 := by
  have h₁ := R.mono (subset_insert a A)
  have h₂ := R.insert_le A a
  change R (insert a A) ≠ R A at h
  omega

lemma cl_eq_of_sub [Finite α] (R : Rank α) (h : A ⊆ R.cl U) (he : R A = R U) :
    R.cl A = R.cl U := by
  rw [R.cl_eq h (he.trans (R.cl_rank _).symm),R.cl_closed]

lemma Base.omit [Finite α] (h : R.Base B) (hi : i ∈ B) :
    R (B \ {i}) + 1 = R univ := by
  rw [R.subrank h.2 diff_subset,ncard_diff_singleton_add_one hi,R.base_ncard h]

lemma Base.self_support [Finite α] (h : R.Base B) (hi : i ∈ B) :
    i ∉ R.cl (B \ {i}) := by
  intro he
  change R (insert i (B \ {i})) = R (B \ {i}) at he
  rw [insert_diff_singleton,insert_eq_of_mem hi,h.1] at he
  have := h.omit hi
  omega

end Rank

/-- A cycle of the permutation of B. The exit condition rules out
    nonempty proper invariant subsets. -/
structure Orbit (R : Rank α) (B : Set α) (σ : α → α) : Prop where
  base : R.Base B
  perm : BijOn σ B B
  moved : ∀ i ∈ B, σ i ≠ i
  exits : ∀ I ⊂ B, I.Nonempty → ∃ i ∈ I, σ i ∉ I

/-- The original column, with tail and head omitted. -/
def cut (B : Set α) (σ : α → α) (i : α) : Set α := B \ {i,σ i}

/-- One new item inserted in the column. -/
def half (B : Set α) (σ : α → α) (i a : α) : Set α := insert a (cut B σ i)

/-- A matched ordering of the first basis. -/
def Matched (R : Rank α) (B X : Set α) (x : α → α) : Prop :=
  BijOn x B X ∧ ∀ i ∈ B, x i ∉ R.cl (B \ {i})

/-- Each column contains all but the two endpoints of its edge,
    and its span excludes the head. -/
def Directed (R : Rank α) (B : Set α) (σ : α → α) (D : α → Set α) : Prop :=
  ∀ i ∈ B, cut B σ i ⊆ D i ∧ σ i ∉ R.cl (D i)

namespace Orbit
variable (O : Orbit R B σ)
include O

lemma head (hi : i ∈ B) : σ i ∈ B := O.perm.mapsTo hi

lemma add_head (hi : i ∈ B) :
    insert (σ i) (cut B σ i) = B \ {i} := by
  ext a
  have hm := O.moved i hi
  have hh := O.head hi
  by_cases he : a = σ i
  · simp [he,hh,hm]
  · simp [cut,he]

lemma add_tail (hi : i ∈ B) :
    insert i (cut B σ i) = B \ {σ i} := by
  ext a
  have hm := (O.moved i hi).symm
  by_cases he : a = i
  · simp [he,hi,hm]
  · simp [cut,he]

lemma cut_rank [Finite α] (hi : i ∈ B) : R (cut B σ i) + 2 = R univ := by
  have hh := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨hi,O.head hi⟩)
  rw [ncard_pair (O.moved _ hi).symm] at hh
  rw [R.subrank O.base.2 (show cut B σ i ⊆ B from diff_subset),← R.base_ncard O.base]
  exact hh

/-- A matched element of the first row gives a hyperplane avoiding the head. -/
lemma half_rank [Finite α] (hi : i ∈ B) (ha : a ∉ R.cl (B \ {i})) :
    R (half B σ i a) + 1 = R univ ∧ σ i ∉ R.cl (half B σ i a) := by
  have hm : cut B σ i ⊆ B \ {i} := by rw [← O.add_head hi]; exact subset_insert _ _
  have hh := R.grow (show a ∉ R.cl (cut B σ i) from fun h ↦ ha (R.cl_mono hm h))
  have hc := O.cut_rank hi
  have hr := O.base.omit hi
  have hu := R.grow ha
  unfold half
  refine ⟨by omega,?_⟩
  change R (insert (σ i) (insert a (cut B σ i))) ≠ R (insert a (cut B σ i))
  rw [insert_comm,O.add_head hi]
  omega

lemma directs [Finite α] (hx : Matched R B X x) :
    Directed R B σ (fun i ↦ half B σ i (x i)) :=
  fun i hi ↦ ⟨subset_insert _ _,(O.half_rank hi (hx.2 i hi)).2⟩

lemma tail_in [Finite α] (hi : i ∈ B) (ha : a ∉ R.cl (B \ {i}))
    (ha' : a ∈ R.cl (B \ {σ i})) : i ∈ R.cl (half B σ i a) := by
  have hm : cut B σ i ⊆ B \ {σ i} := by rw [← O.add_tail hi]; exact subset_insert _ _
  have hs : half B σ i a ⊆ R.cl (B \ {σ i}) :=
    insert_subset_iff.mpr ⟨ha',hm.trans (R.subset_cl _)⟩
  have he := (O.half_rank hi ha).1
  have he' := O.base.omit (O.head hi)
  rw [R.cl_eq_of_sub hs (by omega)]
  exact R.subset_cl _ ⟨hi,(O.moved _ hi).symm⟩

lemma witness_other (hd : Directed R B σ D) (hi : i ∈ B)
    {j : α} (hj : j ∈ B) (hji : j ≠ i) (hn : σ i ≠ j) :
    σ i ∈ R.cl (D j) := by
  have he : σ i ≠ σ j := fun h ↦ hji (O.perm.injOn hj hi h.symm)
  exact R.subset_cl _ ((hd j hj).1 ⟨O.head hi,by simp [hn,he]⟩)

lemma proper (hd : Directed R B σ D) (hI : I ⊂ B) : R.Witnesses D I := by
  intro J hJ hn
  have hj : J ⊂ B := ⟨hJ.trans hI.1,fun h ↦ hI.2 (h.trans hJ)⟩
  obtain ⟨i,hi,he⟩ := O.exits J hj hn
  exact ⟨i,hi,σ i,(hd i (hj.1 hi)).2,fun j hj' hji ↦
    O.witness_other hd (hj.1 hi) (hj.1 hj') hji (fun h ↦ he (h ▸ hj'))⟩

/-- The full cycle is also witnessed if one tail lies in its own flat. -/
lemma entire (hd : Directed R B σ D) (hi : i ∈ B) (ht : i ∈ R.cl (D i)) :
    R.Witnesses D B := by
  intro J hJ hn
  rcases hJ.eq_or_ssubset with rfl | h
  · obtain ⟨j,hj,rfl⟩ := O.perm.surjOn hi
    refine ⟨j,hj,σ j,(hd j hj).2,?_⟩
    intro k hk hkj
    by_cases he : σ j = k
    · subst k; exact ht
    exact O.witness_other hd hj hk hkj he
  · exact O.proper hd h J (Subset.refl _) hn

end Orbit
end Rota.Delta
