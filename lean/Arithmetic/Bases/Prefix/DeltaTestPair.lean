import Arithmetic.Bases.Prefix.DeltaSafety
import Arithmetic.Bases.Prefix.DeltaComponents

/-! A local test is always passed in one of two orientations of an
    independent projected pair. Every block with at least three coordinates
    and its own projected basis contains a passing ordered triple. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B A D U Z : Set α}
  {x y z i j k : α} {f : α → α}

namespace Rank

lemma pair_choice (R : Rank α) (hxy : R {x,y} = 2) (hz : z ∈ R.live) :
    R {x,z} = 2 ∨ R {y,z} = 2 := by
  obtain ⟨hx,hy⟩ := R.pair_live hxy
  by_contra! h
  exact (R.pair_cl_iff hx hy).mp hxy
    ((R.cl_congr hx hz h.1).trans (R.cl_congr hy hz h.2).symm)

lemma projection_basis (hB : R.Base B) (ha : A ⊆ B)
    (hz : (R.over (B \ A)).Base Z) (hd : D ⊆ A) : R.over (B \ D) Z = D.ncard := by
  have hc := ncard_diff_add_ncard_of_subset (hd.trans ha)
  rw [R.base_ncard hB] at hc
  have hr := R.subrank hB.2 (show B \ D ⊆ B from diff_subset)
  have hu := R.over_univ (B \ D)
  have hv := R.over_univ (B \ A)
  have h₁ := R.over_add (B \ A) Z
  have h₂ := R.over_add (B \ D) Z
  have he := hz.1
  have hm := R.mono (union_subset_union_left Z (diff_subset_diff_right
    (s := B) hd))
  have hmax := R.max ((B \ D) ∪ Z)
  omega

lemma clear_reverse (hB : R.Base B) (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B)
    (hp : R.over (B \ {i,j}) {x,y} = 2) :
    R.Clear B x y j k ∨ R.Clear B y x i k := by
  by_contra! h
  obtain ⟨_,hx,_,_,hjk⟩ := not_not.mp h.1
  obtain ⟨_,_,_,_,hik⟩ := not_not.mp h.2
  let L := R.res {x,y} B
  have hxy : L {i,j} = 2 := by
    rw [projection hB _ (pair_subset_iff.mpr ⟨hi,hj⟩),hp]
  have hl : k ∈ L.live := by
    rw [mem_live,projection hB _ (singleton_subset_iff.mpr hk)]
    have hh := (R.over (B \ {k})).mono (show {x} ⊆ ({x,y} : Set α) by simp)
    rw [(R.hits_iff _ _ _).mp hx] at hh
    exact hh.antisymm' (by rw [← projection hB _ (singleton_subset_iff.mpr hk)]; exact L.singleton _)
  rw [pair_comm y x] at hik
  rcases L.pair_choice hxy hl with he | he
  · rw [projection hB _ (pair_subset_iff.mpr ⟨hi,hk⟩)] at he
    omega
  · rw [projection hB _ (pair_subset_iff.mpr ⟨hj,hk⟩)] at he
    omega

lemma parallel_of_failure (h : ¬ R.Clear B x y j k) :
    (R.over (B \ {j,k})).cl {x} = (R.over (B \ {j,k})).cl {y} := by
  obtain ⟨hx,_,hy,_,hr⟩ := not_not.mp h
  exact (R.over _).cl_congr (hx.live (mem_insert _ _)) (hy.live (mem_insert _ _)) (by omega)

end Rank

/-- The promised test for blocks of size at least three. -/
theorem good_in_block (hB : R.Base B) (ha : A ⊆ B)
    (hf : (R.over (B \ A)).Base (f '' A)) (hn : 3 ≤ A.ncard) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R.Good B f i j k := by
  obtain ⟨a,b,c,ha',hb,hc,hab,hac,hbc⟩ := (two_lt_ncard_iff).mp hn
  have hh := Rank.projection_basis hB ha hf (pair_subset_iff.mpr ⟨hb,hc⟩)
  rw [ncard_pair hbc] at hh
  by_contra! h
  have h₁ := Rank.parallel_of_failure (h a ha' b hb c hc hab hac hbc)
  have h₂ := Rank.parallel_of_failure (h a ha' c hc b hb hac hab hbc.symm)
  rw [pair_comm c b] at h₂
  have hu : R.over (B \ {b,c}) (f '' A) ≤ 1 := by
    apply Rank.rank_one_of_const_cl _ (f b)
    rintro _ ⟨i,hi,rfl⟩ _
    by_cases hib : i = b
    · rw [hib]
    by_cases hic : i = c
    · rw [hic]; exact h₂.symm.trans h₁
    exact Rank.parallel_of_failure (h i hi b hb c hc hib hic hbc)
  omega

end Rota.Delta
