import Arithmetic.Bases.Prefix.DeltaRank

/-! Dual ranks, contractions and the rank-two obstruction graphs. -/
noncomputable section
open Set
namespace Rota.Delta.Rank
variable {α : Type*} [Finite α]
variable (R : Rank α) {U T Z X Y S : Set α} {x y : α}

lemma dual_bound (Z S : Set α) :
    R Z ≤ (Z ∩ S).ncard + R (Z \ S) := by
  have h := R.inc_le (show Z \ S ⊆ Z from diff_subset)
  have h' := ncard_inter_add_ncard_diff_eq_ncard Z S
  omega

/-- Duality on the restriction to Z, with loops outside Z. -/
def dual (Z : Set α) : Rank α where
  val S := (Z ∩ S).ncard + R (Z \ S) - R Z
  mono := by
    intro A B h
    dsimp only
    have h' := R.inc_le (show Z \ B ⊆ Z \ A from diff_subset_diff_right h)
    have ha := ncard_inter_add_ncard_diff_eq_ncard Z A
    have hb := ncard_inter_add_ncard_diff_eq_ncard Z B
    omega
  cap S := by
    have h := R.mono (show Z \ S ⊆ Z from diff_subset)
    have h' := ncard_mono (show Z ∩ S ⊆ S from inter_subset_right)
    omega
  sub A B := by
    have h := R.sub (Z \ A) (Z \ B)
    rw [show (Z \ A) ∩ (Z \ B) = Z \ (A ∪ B) by ext; simp; grind,
        show (Z \ A) ∪ (Z \ B) = Z \ (A ∩ B) by ext; simp; grind] at h
    have hc := ncard_union_add_ncard_inter (Z ∩ A) (Z ∩ B)
    rw [← inter_union_distrib_left, ← inter_inter_distrib_left] at hc
    have h₁ := R.dual_bound Z A
    have h₂ := R.dual_bound Z B
    have h₃ := R.dual_bound Z (A ∩ B)
    have h₄ := R.dual_bound Z (A ∪ B)
    omega

lemma dual_add (Z S : Set α) :
    R.dual Z S + R Z = (Z ∩ S).ncard + R (Z \ S) :=
  Nat.sub_add_cancel (R.dual_bound _ _)

lemma dual_live_subset (Z : Set α) : (R.dual Z).live ⊆ Z := by
  intro x hx
  by_contra hn
  have hh := R.dual_add Z {x}
  rw [show Z ∩ {x} = ∅ by ext; simp; grind, ncard_empty,
      show Z \ {x} = Z by ext; simp; grind] at hh
  change R.dual Z {x} = 1 at hx
  omega

/-- The residual dual records allowed deletions while retaining a quotient basis. -/
def res (U Z : Set α) : Rank α := (R.over U).dual Z

lemma res_live_subset (U Z : Set α) : (R.res U Z).live ⊆ Z :=
  (R.over U).dual_live_subset _

lemma res_rank (hZ : R.Base Z) (U : Set α) : R.res U Z univ = R U := by
  have hu := (R.over U).dual_add Z univ
  rw [inter_univ, diff_univ, (R.over U).empty] at hu
  have h₁ := R.over_add U Z
  have h₂ := R.mono (show Z ⊆ U ∪ Z from subset_union_right)
  have h₃ := R.max (U ∪ Z)
  obtain ⟨h₄,h₅⟩ := hZ
  unfold res
  omega

lemma res_diff (hZ : R.Base Z) (hS : S ⊆ Z) (U : Set α) :
    R.res U Z (Z \ S) = R.over S U := by
  have h := (R.over U).dual_add Z (Z \ S)
  rw [inter_eq_self_of_subset_right diff_subset, diff_diff_cancel_left hS] at h
  have h₁ := R.over_add U Z
  have h₂ := R.mono (show Z ⊆ U ∪ Z from subset_union_right)
  have h₃ := R.max (U ∪ Z)
  have h₄ := R.over_add U S
  rw [union_comm] at h₄
  have h₅ := R.over_add S U
  have h₆ := ncard_diff_add_ncard_of_subset hS
  have h₇ := R.subrank hZ.2 hS
  obtain ⟨h₈,h₉⟩ := hZ
  unfold res
  omega

lemma res_live_spans (hZ : R.Base Z) (U : Set α) :
    U ⊆ R.cl (R.res U Z).live := by
  apply R.over_zero_iff.mp
  rw [← R.res_diff hZ (R.res_live_subset U Z)]
  by_contra h
  obtain ⟨x,hx,hx'⟩ := (R.res U Z).rank_pos_iff.mp (Nat.pos_of_ne_zero h)
  exact hx.2 hx'

lemma res_pair_iff (hZ : R.Base Z) (hU : R U = 2) :
    R.res U Z {x,y} = 2 ↔
    x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ (R.over U).Base (Z \ {x,y}) := by
  have hp : ∀ (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y),
      R.res U Z {x,y} + R univ = 2 + R (U ∪ (Z \ {x,y})) := by
    intro hx hy hne
    have h := (R.over U).dual_add Z {x,y}
    rw [inter_eq_self_of_subset_right (pair_subset_iff.mpr ⟨hx,hy⟩), ncard_pair hne] at h
    have h₁ := R.over_add U Z
    have h₂ := R.over_add U (Z \ {x,y})
    have h₃ := R.mono (show Z ⊆ U ∪ Z from subset_union_right)
    have h₄ := R.max (U ∪ Z)
    have h₅ := hZ.1
    unfold res
    omega
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := (R.res U Z).pair_live h
    have hne := (R.res U Z).ind_pair_ne h
    have h₁ := R.res_live_subset U Z hx
    have h₂ := R.res_live_subset U Z hy
    have he := hp h₁ h₂ hne
    have hf := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨h₁,h₂⟩)
    rw [ncard_pair hne] at hf
    have ht := R.over_add U (Z \ {x,y})
    have hu := R.over_univ U
    have hz := R.base_ncard hZ
    exact ⟨h₁,h₂,hne,by constructor <;> omega⟩
  · rintro ⟨hx,hy,hne,hb⟩
    have he := hp hx hy hne
    have ht := R.over_add U (Z \ {x,y})
    have hu := R.over_univ U
    have h := hb.1
    omega

/-- T is a complement to a two-dimensional layer U. -/
structure Comp (R : Rank α) (U T : Set α) : Prop where
  low : R U = 2
  high : R T + 2 = R univ
  join : R (T ∪ U) = R univ

namespace Comp

variable {R : Rank α}

omit [Finite α] in
lemma dim (h : R.Comp U T) : R.over T univ = 2 := by
  have h₁ := R.over_univ T
  have h₂ := h.high
  omega

omit [Finite α] in
lemma rel (h : R.Comp U T) : R.over T U = 2 := by
  have h₁ := R.over_add T U
  have h₂ := h.high
  have h₃ := h.join
  omega

lemma rel_of_subcl (h : R.Comp U T) (hs : S ⊆ R.cl T) : R.over S U = 2 := by
  have hh := R.over_anti hs U
  have h' := R.over_add (R.cl T) U
  rw [R.cl_rank] at h'
  have hn := R.mono (union_subset_union_left U (R.subset_cl T))
  have hc := h.join
  have hp := h.high
  have hk := R.over_le S U
  have hu := h.low
  omega

lemma res_active (h : R.Comp U T) (hZ : R.Base Z) :
    R.res U Z (Z ∩ (R.over T).live) = 2 := by
  let K := Z \ (R.over T).live
  have hk : K ⊆ Z := diff_subset
  have hs : K ⊆ R.cl T := by
    rintro x ⟨hx,hx'⟩
    change ¬ R.over T {x} = 1 at hx'
    rw [R.mem_cl_iff]
    have hh := (R.over T).singleton x
    omega
  rw [show Z ∩ (R.over T).live = Z \ K by unfold K; ext; simp,
      R.res_diff hZ hk, h.rel_of_subcl hs]

lemma other_active (h : R.Comp U T) (hZ : R.Base Z) :
    R.over T (R.res U Z).live = 2 := by
  let L := (R.res U Z).live
  have hs := R.res_live_spans hZ U
  have ha := R.over_anti (show L ⊆ T ∪ L from subset_union_right) U
  have ha' : R.over L U = 0 := R.over_zero_iff.mpr hs
  have hb := R.over_add (T ∪ L) U
  have hd := R.mono (show T ∪ U ⊆ (T ∪ L) ∪ U from
    union_subset_union_left U subset_union_left)
  have he := R.max (T ∪ L)
  have hf := R.over_add T L
  have hh := h.high
  have hj := h.join
  change R.over T L = 2
  omega

end Comp
end Rota.Delta.Rank
