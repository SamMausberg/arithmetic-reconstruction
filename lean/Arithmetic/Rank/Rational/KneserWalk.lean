import Arithmetic.Rank.Rational.KneserSets

/-! Building the relevant cyclic list of subsets from an exchange path. -/
namespace RankGap.Kneser
open Finset

variable {α : Type*} [DecidableEq α] {E A B C D U : Finset α} {m k d r : ℕ}

theorem via (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (h : Disjoint A B) (hs : C ⊆ A ∪ B) :
    ∃ p : Chain (A ∪ B) m A B m, ∃ t ≤ m, p.atStep t = C := by
  let a : Good (A ∪ B) m A := ⟨subset_union_left,ha.2⟩
  let b : Good (A ∪ B) m B := ⟨subset_union_right,hb.2⟩
  let c : Good (A ∪ B) m C := ⟨hs,hc.2⟩
  obtain ⟨p,_⟩ := path a c
  obtain ⟨q,_⟩ := path c b
  let u := (A \ C).card
  let v := (C \ B).card
  have he : u+v=m := by
    have hu : C \ B = A ∩ C := by
      ext x
      constructor
      · intro h₀
        have ht := mem_sdiff.mp h₀
        exact mem_inter.mpr ⟨(mem_union.mp (hs ht.1)).resolve_right ht.2,ht.1⟩
      · intro h₀
        have ht := mem_inter.mp h₀
        exact mem_sdiff.mpr ⟨ht.2,disjoint_left.mp h ht.1⟩
    unfold u v
    rw [hu,card_sdiff_add_card_inter,ha.2]
  let f (i : ℕ) := if i ≤ u then p.atStep i else q.atStep (i-u)
  have h₁ (i) (hi : i ≤ u) : f i = p.atStep i := if_pos hi
  have h₂ (i) (hi : u ≤ i) : f i = q.atStep (i-u) := by
    rcases hi.eq_or_lt with rfl|hlt
    · rw [h₁ _ le_rfl,Nat.sub_self,q.first,p.last]
    exact if_neg hlt.not_ge
  refine ⟨⟨f,(h₁ _ (Nat.zero_le _)).trans p.first,?_,?_,?_⟩,u,by omega,
    (h₁ _ le_rfl).trans p.last⟩
  · rw [h₂ _ (by omega),show m-u=v by omega]
    exact q.last
  · intro i hi
    rcases le_total i u with h₃|h₃
    · rw [h₁ i h₃]
      exact p.good i h₃
    rw [h₂ i h₃]
    exact q.good _ (show i-u ≤ v by omega)
  · intro i hi
    by_cases h₃ : i < u
    · rw [h₁ i h₃.le,h₁ (i+1) h₃]
      exact p.consecutive _ h₃
    rw [h₂ i (by omega),h₂ (i+1) (by omega),show i+1-u=i-u+1 by omega]
    exact q.consecutive _ (show i-u < v by omega)

theorem complement_good (hU : U.card = m+m) (ha : Good U m A) :
    Good U m (U \ A) := by
  refine ⟨sdiff_subset,?_⟩
  rw [card_sdiff_of_subset ha.1,hU,ha.2]
  omega

theorem complement_step (hU : U.card = m+m) (ha : Good U m A) (hb : Good U m B)
    (h : (A ∪ B).card ≤ m+1) : ((U \ A) ∪ (U \ B)).card ≤ m+1 := by
  have he : (U \ A) ∪ (U \ B) = U \ (A ∩ B) := by
    ext z
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [he,card_sdiff_of_subset (inter_subset_left.trans ha.1)]
  have hh := card_union_add_card_inter A B
  rw [ha.2,hb.2] at hh
  omega

namespace Chain

variable (p : Chain U m A B m) (hu : U.card = m+m) (hB : U \ A = B)

def twice (t : ℕ) :=
  if t ≤ m then p.atStep t else U \ p.atStep (t-m)

def cycle (i : ℕ) := p.twice (i % (m+m))

theorem first_half (t : ℕ) (h : t ≤ m) : p.twice t = p.atStep t := if_pos h

include hB in
theorem second_half (t : ℕ) (h : m ≤ t) : p.twice t = U \ p.atStep (t-m) := by
  rcases h.eq_or_lt with rfl|hlt
  · rw [first_half _ _ le_rfl,Nat.sub_self,p.first,p.last,hB]
  exact if_neg hlt.not_ge

include hu in
theorem twice_good (t : ℕ) (h : t ≤ m+m) : Good U m (p.twice t) := by
  unfold twice
  split
  · exact p.good t (by omega)
  exact complement_good hu (p.good _ (by omega))

include hu hB in
theorem twice_step (t : ℕ) (h : t < m+m) :
    (p.twice t ∪ p.twice (t+1)).card ≤ m+1 := by
  by_cases ht : t < m
  · rw [p.first_half _ ht.le,p.first_half _ ht]
    exact p.consecutive t ht
  rw [p.second_half hB _ (by omega),p.second_half hB _ (by omega),
    show t+1-m=t-m+1 by omega]
  exact complement_step hu (p.good _ (by omega)) (p.good _ (by omega)) (p.consecutive _ (by omega))

theorem cycle_period (i : ℕ) : p.cycle (m+m+i) = p.cycle i := by
  simp only [cycle,Nat.add_mod_left]

theorem cycle_first (hm : 0 < m) (i : ℕ) (hi : i ≤ m) : p.cycle i = p.atStep i := by
  rw [cycle,Nat.mod_eq_of_lt (by omega),p.first_half _ hi]

include hu in
theorem cycle_good (hm : 0 < m) (i : ℕ) : Good U m (p.cycle i) :=
  p.twice_good hu _ (Nat.mod_lt _ (by omega)).le

include hu hB in
theorem cycle_step (hm : 0 < m) (i : ℕ) :
    (p.cycle i ∪ p.cycle (i+1)).card ≤ m+1 := by
  let t := i % (m+m)
  have ht : t < m+m := Nat.mod_lt _ (by omega)
  have hw := p.twice_step hu hB t ht
  have hj : (i+1) % (m+m) = (t+1) % (m+m) := by rw [Nat.mod_add_mod]
  rw [cycle, cycle, hj]
  rcases (show t+1 ≤ m+m by omega).eq_or_lt with e|e
  · rw [e,Nat.mod_self,p.first_half 0 (by omega),p.first]
    rw [e,p.second_half hB (m+m) (by omega),show m+m-m=m by omega,p.last] at hw
    have he : U \ B = A := by
      rw [←hB,sdiff_sdiff_right_self]
      exact inter_eq_right.mpr ((p.first ▸ (p.good 0 (Nat.zero_le _))).1)
    rwa [he] at hw
  rw [Nat.mod_eq_of_lt e]
  exact hw

include hB in
theorem disjoint_opp (hm : 0 < m) (i : ℕ) : Disjoint (p.cycle i) (p.cycle (i+m)) := by
  let t := i % (m+m)
  have ht : t < m+m := Nat.mod_lt _ (by omega)
  have hj : (i+m) % (m+m) = (t+m) % (m+m) := by rw [Nat.mod_add_mod]
  change Disjoint (p.twice t) (p.twice ((i+m) % (m+m)))
  rw [hj]
  by_cases h : t < m
  · rw [Nat.mod_eq_of_lt (by omega),p.first_half _ h.le,p.second_half hB _ (by omega),
      Nat.add_sub_cancel]
    exact disjoint_sdiff
  rw [p.second_half hB _ (by omega),show t+m=m+m+(t-m) by omega,Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega),p.first_half _ (by omega)]
  exact Disjoint.symm disjoint_sdiff

end Chain
end RankGap.Kneser
