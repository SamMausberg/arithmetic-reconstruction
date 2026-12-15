import Arithmetic.Bases.Prefix.DeltaFiveUniform
import Arithmetic.Bases.Prefix.DeltaFiveFlex

/-! Replacing one outer label changes the parallel classes of one inner
    row. The exceptional alternative cannot hold both before and after
    a successful replacement. -/
noncomputable section
open Set Function
namespace Rota.Delta.Five
open Rota.Juno

variable {α : Type*} {M : Rank α} {E D U : Set α}
  {B : I → Set α} {p q u : I → α} {i j : I} {x : α}

def wing (p : I → α) (i : I) := p '' (univ \ {i})

lemma wing_mem (p : I → α) (h : j ≠ i) : p j ∈ wing p i :=
  ⟨j,⟨mem_univ _,h⟩,rfl⟩

lemma wing_insert (p : I → α) (i : I) : range p = insert (p i) (wing p i) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases hj : j = i
    · exact Or.inl (congrArg p hj)
    exact Or.inr (wing_mem p hj)
  rintro (rfl|⟨j,_,rfl⟩)
  · exact mem_range_self _
  exact mem_range_self _

lemma wing_update (p : I → α) (i : I) (x : α) :
    range (update p i x) = insert x (wing p i) := by
  rw [wing_insert _ i,update_self]
  congr 1
  apply image_congr
  intro j hj
  exact update_of_ne hj.2 _ _

lemma wing_rank (h : M (range p) = 3) (i : I) :
    M (wing p i) = 2 ∧ p i ∉ M.cl (wing p i) := by
  have hh := M.insert_le (wing p i) (p i)
  rw [wing_insert p i] at h
  have hl : M (wing p i) ≤ 2 := by
    apply (M.cap _).trans
    apply (ncard_image_le (s := univ \ ({i} : Set I))).trans
    have hc := ncard_diff_singleton_add_one (mem_univ i)
    rw [ncard_univ,Nat.card_fin] at hc
    omega
  change _ ∧ M (insert (p i) (wing p i)) ≠ M (wing p i)
  omega

lemma Chosen.update_left (h : Chosen B p q) (hx : x ∈ rest B p q i) :
    Chosen B (update p i x) q := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    exact ⟨hx.1,(h i).2.1,fun h' ↦ hx.2 (by simp [h'])⟩
  rw [update_of_ne hj]
  exact h j

lemma rest_eq (h : j ≠ i) : rest B (update p i x) q j = rest B p q j := by
  rw [rest,rest,update_of_ne h]

lemma rest_gain (h : Chosen B p q) (hx : x ∈ rest B p q i) :
    p i ∈ rest B (update p i x) q i := by
  obtain ⟨hp,hq,hpq⟩ := h i
  have hpx : p i ≠ x := fun he ↦ hx.2 (by rw [← he]; exact mem_insert _ _)
  rw [rest,update_self]
  exact ⟨hp,by simp [hpx,hpq]⟩

variable [Finite α]

lemma no_two_exceptions {v : I → α}
    (hr : Simple (M.over U) B) (h : Chosen B p q) (hx : x ∈ rest B p q i)
    (hold : Exceptional M B U p q u)
    (hnew : Exceptional M B U (update p i x) q v) : False := by
  let j := i+1
  have hj : j ≠ i := (show ∀ i : I, i+1 ≠ i by decide) i
  obtain ⟨y,hy,hpy⟩ := hnew.common i j (p i) (rest_gain h hx)
  rw [rest_eq hj] at hy
  obtain ⟨z,hz,hyz⟩ := hold.common j i y hy
  have hy' : y ≠ p j := fun h' ↦ hy.2 (by rw [h']; exact mem_insert _ _)
  have hz' : p i ≠ z := fun h' ↦ hz.2 (by rw [← h']; exact mem_insert _ _)
  let N := M.over U
  have hy1 : N {y} = 1 := (N.pair_live (hr j y hy.1 _ (h j).1 hy')).1
  have collapse {a : α} (hl : N {a,y} < 2) : a ∈ N.cl {y} := by
    have hm := N.mono (show ({y} : Set α) ⊆ {a,y} by simp)
    change N {a,y} = N {y}
    omega
  have hh := N.mono (pair_subset_iff.mpr ⟨collapse hpy,collapse
    (show N {z,y} < 2 by rw [pair_comm]; exact hyz)⟩)
  have h₁ : N {p i,z} = 2 := hr i _ (h i).1 z hz.1 hz'
  rw [h₁,N.cl_rank,hy1] at hh
  omega

lemma Plan.modify (h : Plan M B D U p q u) (he : Blocks M E D U)
    (hb : Bases M B) (hr : Simple (M.over U) B)
    {a : I → I} (hopt : ∀ j, (lifts M U u (a j)).Base (rest B p q j))
    (hi : Flexible a i) (hx : x ∈ rest B p q i)
    (hf : M.over D (range (update p i x)) = 3) :
    ∃ v, Plan M B D U (update p i x) q v := by
  have hc := h.labels.update_left hx
  obtain ⟨t,ht⟩ := hr.some_lift he hb h.bij diff_subset (hc.rest_size hb he.five i)
  obtain ⟨e,hei,hee⟩ := hi t
  have he' : BijOn e univ univ :=
    ⟨mapsTo_univ _ _,e.injective.injOn,fun j _ ↦ ⟨e.symm j,mem_univ _,e.apply_symm_apply j⟩⟩
  refine ⟨u ∘ e,h.bij.comp he',hc,hf,h.right,?_⟩
  intro j
  change (lifts M U u (e j)).Base _
  by_cases hj : j = i
  · subst j
    rw [hei]
    exact ht
  rw [rest_eq hj]
  rcases hee j hj with hh|hh
  · rw [hh]
    exact h.assigned j
  rw [hh]
  exact hopt j

lemma Plan.blocked (h : Plan M B D U p q u) (bridge : BridgeStatement α)
    (he : Blocks M E D U) (hb : Bases M B) (hr : Simple (M.over U) B)
    (hbad : ¬ Solved M E B)
    {a : I → I} (hopt : ∀ j, (lifts M U u (a j)).Base (rest B p q j))
    (hi : Flexible a i) :
    rest B p q i ⊆ (M.over D).cl (wing p i) := by
  intro x hx
  by_contra ho
  have hf : M.over D (range (update p i x)) = 3 := by
    rw [wing_update,(M.over D).grow ho,(wing_rank h.left i).1]
  obtain ⟨v,h'⟩ := h.modify he hb hr hopt hi hx hf
  exact no_two_exceptions hr h.labels hx (exceptional_of_plan bridge he h hbad)
    (exceptional_of_plan bridge he h' hbad)

end Rota.Delta.Five
