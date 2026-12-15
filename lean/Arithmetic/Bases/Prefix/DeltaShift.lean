import Arithmetic.Bases.Prefix.DeltaCircuit

/-! If no ordering of the two extra rows succeeds, support matching
    can be shifted around the cycle indefinitely. In particular the first
    basis has full support at every coordinate. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B I X Y A U : Set α}
  {σ x y : α → α} {D : α → Set α} {i a b : α}

/-- Completing the prescribed missing pairs to spanning columns. -/
def Finish (R : Rank α) (B : Set α) (σ : α → α) (X Y : Set α) : Prop :=
  ∃ x y, BijOn x B X ∧ BijOn y B Y ∧
    ∀ i ∈ B, R (cut B σ i ∪ {x i,y i}) = R univ

/-- A common obstruction to the Hall step. -/
def Blocker (R : Rank α) (B : Set α) (σ x : α → α) (b : α) : Prop :=
  ∀ i ∈ B, b ∈ R.cl (half B σ i (x i))

/-- Every member of X has full support with respect to B. -/
def Full (R : Rank α) (B X : Set α) : Prop :=
  ∀ i ∈ B, ∀ a ∈ X, a ∉ R.cl (B \ {i})

lemma Full.matched (h : Full R B X) (hx : BijOn x B X) : Matched R B X x :=
  ⟨hx,fun i hi ↦ h i hi _ (hx.mapsTo hi)⟩

namespace Rank.Base
variable [Finite α]

lemma nonloop (h : R.Base X) (ha : a ∈ X) : a ∈ R.live := by
  rw [Rank.mem_live,R.subrank h.2 (singleton_subset_iff.mpr ha),ncard_singleton]

lemma two (h : R.Base X) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : R {a,b} = 2 := by
  rw [R.subrank h.2 (pair_subset_iff.mpr ⟨ha,hb⟩),ncard_pair hne]

end Rank.Base

namespace Orbit
variable [Finite α] (O : Orbit R B σ)
include O

lemma finish (hx : Matched R B X x) (hy : BijOn y B Y)
    (hh : ∀ i ∈ B, y i ∉ R.cl (half B σ i (x i))) : Finish R B σ X Y := by
  refine ⟨x,y,hx.1,hy,?_⟩
  intro i hi
  have hg := R.grow (hh i hi)
  have he : cut B σ i ∪ {x i,y i} = insert (y i) (half B σ i (x i)) := by
    rw [union_insert,union_singleton,insert_comm]
    rfl
  rw [he,hg,(O.half_rank hi (hx.2 i hi)).1]

lemma blocker [Nonempty α] (hY : R.Base Y) (hn : ¬ Finish R B σ X Y)
    (hx : Matched R B X x) : ∃ b ∈ Y, Blocker R B σ x b := by
  by_contra hh
  obtain ⟨y,hy,hh'⟩ := R.avoid O.base hY (fun _ h ↦ O.proper (O.directs hx) h) hh
  exact hn (O.finish hx hy hh')

lemma next_hit [Nonempty α] (hY : R.Base Y) (hn : ¬ Finish R B σ X Y)
    (hx : Matched R B X x) (hi : i ∈ B) : x i ∉ R.cl (B \ {σ i}) := by
  intro hh
  have hw := O.entire (O.directs hx) hi (O.tail_in hi (hx.2 _ hi) hh)
  obtain ⟨y,hy,hh'⟩ := R.avoid_all O.base hY hw
  exact hn (O.finish hx hy hh')

lemma shift [Nonempty α] (hY : R.Base Y) (hn : ¬ Finish R B σ X Y)
    (hx : Matched R B X x) : Matched R B X (x ∘ invFunOn σ B) := by
  have hi := O.perm.invOn_invFunOn
  refine ⟨hx.1.comp (BijOn.symm hi.symm O.perm),?_⟩
  intro j hj
  obtain ⟨i,hi',rfl⟩ := O.perm.surjOn hj
  rw [comp_apply,hi.1 hi']
  exact O.next_hit hY hn hx hi'

/-- A failed cycle would force every ordering to respect the fundamental
    supports of the first basis. -/
lemma full [Nonempty α] (hX : R.Base X) (hY : R.Base Y) (hn : ¬ Finish R B σ X Y) :
    Full R B X := by
  intro i hi a ha
  let A := {j ∈ B | ∃ x, Matched R B X x ∧ x j = a}
  obtain ⟨x,hx,hm⟩ := R.match_support O.base hX
  have hnA : A.Nonempty := by
    obtain ⟨j,hj,he⟩ := hx.surjOn ha
    exact ⟨j,hj,x,⟨hx,hm⟩,he⟩
  have hAB : A ⊆ B := fun _ h ↦ h.1
  have hBA : B ⊆ A := by
    by_contra he
    obtain ⟨j,⟨hj,z,hz,h⟩,hbad⟩ := O.exits A ⟨hAB,he⟩ hnA
    exact hbad ⟨O.head hj,_,O.shift hY hn hz,by
      rw [comp_apply,O.perm.invOn_invFunOn.1 hj,h]⟩
  obtain ⟨_,z,hz,rfl⟩ := hBA hi
  exact hz.2 i hi

/-- A common obstruction cannot be a loop in any of the two-dimensional
    projections. Replacing that column by the tail would give a witnessed
    family with common intersection of rank zero. -/
lemma active (hx : Matched R B X x) (hb : Blocker R B σ x b)
    (hl : b ∈ R.live) (hi : i ∈ B) : b ∉ R.cl (cut B σ i) := by
  classical
  intro he
  let D (j : α) := if j = i then B \ {σ i} else half B σ j (x j)
  have hs : cut B σ i ⊆ B \ {σ i} := by rw [← O.add_tail hi]; exact subset_insert _ _
  have hd : Directed R B σ D := by
    intro j hj
    by_cases he : j = i
    · subst j
      rw [show D i = B \ {σ i} from if_pos rfl]
      exact ⟨hs,O.base.self_support (O.head hi)⟩
    rw [show D j = _ from if_neg he]
    exact O.directs hx j hj
  have ht : i ∈ R.cl (D i) := by
    rw [show D i = B \ {σ i} from if_pos rfl]
    exact R.subset_cl _ ⟨hi,(O.moved _ hi).symm⟩
  have hh : ∀ j ∈ B, {b} ⊆ R.cl (D j) := by
    intro j hj
    apply singleton_subset_iff.mpr
    by_cases h : j = i
    · subst j
      rw [show D i = B \ {σ i} from if_pos rfl]
      exact R.cl_mono hs he
    rw [show D j = _ from if_neg h]
    exact hb j hj
  have hh' := R.witness_rank (O.entire hd hi ht) hh
  rw [show R {b} = 1 from hl,R.base_ncard O.base] at hh'
  omega

end Orbit
end Rota.Delta
