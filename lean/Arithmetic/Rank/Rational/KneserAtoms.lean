import Arithmetic.Rank.Rational.KneserProduct

/-! At equality the projections split into projections for single elements.
All identities here are valid in positive characteristic. -/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section
open scoped Classical
variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E A B C D S : Finset α} {m n : ℕ}
    {P : Finset α → End K W}

def value (E : Finset α) (m : ℕ) (P : Finset α → End K W) (S : Finset α) :=
  if h : ∃ x, ∃ A B, Good E m A ∧ Good E m B ∧ A ∩ B = S ∧ P A*P B=x then
    Classical.choose h else 0

def atom (E : Finset α) (m : ℕ) (P : Finset α → End K W) (i : α) :=
  value E m P {i}

namespace Tight
variable (T : Tight E m n P)
include T

theorem value_eq (ha : Good E m A) (hb : Good E m B) (hs : A ∩ B = S) :
    value E m P S = P A * P B := by
  have h : ∃ x, ∃ A B, Good E m A ∧ Good E m B ∧ A ∩ B = S ∧ P A*P B=x :=
    ⟨_,A,B,ha,hb,hs,rfl⟩
  rw [value, dif_pos h]
  obtain ⟨C,D,hc,hd,he,hf⟩ := h.choose_spec
  exact hf.symm.trans (T.same hc hd ha hb (he.trans hs.symm))

omit [FiniteDimensional K W] in
theorem pair_exists (hs : S ⊆ E) (hc : S.card ≤ m) :
    ∃ A B, Good E m A ∧ Good E m B ∧ A ∩ B = S := by
  obtain ⟨A,ha,h⟩ := superset hs hc (by have := T.space; omega)
  obtain ⟨B,hb,he,_⟩ := bridge h h ha T.space (by simp [ha.2])
  exact ⟨A,B,ha,hb,he⟩

theorem fixed (ha : Good E m A) (hs : S ⊆ A) :
    P A * value E m P S = value E m P S ∧ value E m P S * P A = value E m P S := by
  obtain ⟨B,hb,he,_⟩ := bridge hs hs ha T.space (by simp [ha.2])
  rw [T.value_eq ha hb he]
  constructor
  · rw [← mul_assoc,T.F.1 A ha]
  rw [mul_assoc, T.comm hb ha, ← mul_assoc, T.F.1 A ha]

theorem value_empty : value E m P ∅ = 0 := by
  obtain ⟨A,B,ha,hb,he⟩ := T.pair_exists (empty_subset _) (by simp)
  rw [T.value_eq ha hb he]
  exact T.F.2.2 _ _ ha hb (disjoint_iff_inter_eq_empty.mpr he)

theorem value_split (hs : S ⊆ E) (hc : S.card ≤ m) {i : α} (hi : i ∈ S) :
    value E m P S = value E m P (S.erase i) + atom E m P i := by
  obtain ⟨A,B,ha,hb,he⟩ := T.pair_exists hs hc
  have hi' : i ∈ A ∩ B := he.symm ▸ hi
  obtain ⟨hiA,hiB⟩ := mem_inter.mp hi'
  have hu : (A ∪ B).card < E.card :=
    (card_union_le A B).trans_lt (by rw [ha.2,hb.2]; have := T.space; omega)
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hu
  have hjA : j ∉ A := fun h => hj' (mem_union_left _ h)
  have hjB : j ∉ B := fun h => hj' (mem_union_right _ h)
  have hij : i ≠ j := fun h => hjA (h ▸ hiA)
  let C := insert j (B.erase i)
  have hC : Good E m C := by
    refine ⟨insert_subset hj ((erase_subset _ _).trans hb.1),?_⟩
    unfold C
    rw [card_insert_of_notMem (fun h => hjB (mem_of_mem_erase h)),card_erase_of_mem hiB,hb.2]
    have := T.pos
    omega
  have hcut : A ∩ C = S.erase i := by
    rw [← he]
    ext z
    by_cases hz : z = j
    · simp [hz,hjA]
    simp [C,hz,and_left_comm]
  have hn : i ∉ C := by simp [C,hij]
  have hm : ({i} : Finset α).card ≤ m := by rw [card_singleton]; exact T.pos
  obtain ⟨D,hD,h₁,h₂⟩ := avoid (singleton_subset_iff.mpr (hs hi)) hm
    (show Disjoint {i} C from disjoint_singleton_left.mpr hn)
    (by rw [hC.2]; have := T.space; omega)
  have hcut' : B ∩ D = {i} := by
    refine Subset.antisymm ?_ (subset_inter (singleton_subset_iff.mpr hiB) h₁)
    intro x hx
    obtain ⟨h₃,h₄⟩ := mem_inter.mp hx
    by_contra h
    exact disjoint_left.mp h₂ h₄ (mem_insert_of_mem (mem_erase.mpr
      ⟨fun he => h (mem_singleton.mpr he),h₃⟩))
  have hsub : B ⊆ C ∪ D := by
    intro x hx
    by_cases he : x = i
    · exact mem_union_right _ (h₁ (mem_singleton.mpr he))
    exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨he,hx⟩))
  have hfix := (T.fixed hb (show S.erase i ⊆ B from
    (erase_subset _ _).trans (he ▸ inter_subset_right))).2
  have hfix' := (T.fixed ha (singleton_subset_iff.mpr hiA)).1
  have hz : (P A * P B) * P C = value E m P (S.erase i) := by
    rw [mul_assoc,T.comm hb hC,← mul_assoc,← T.value_eq ha hC hcut,hfix]
  have hw : (P A * P B) * P D = atom E m P i := by
    rw [mul_assoc,← T.value_eq hb hD hcut',hfix',atom]
  rw [T.value_eq ha hb he,← hz,← hw,← mul_add,mul_assoc,T.right hC hD hb h₂.symm hsub]

theorem value_sum (hs : S ⊆ E) (hc : S.card ≤ m) :
    value E m P S = ∑ i ∈ S, atom E m P i := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,T.value_empty]
  | @insert i S hi ih =>
    have h := (erase_subset i (insert i S)).trans hs
    rw [erase_insert hi] at h
    rw [T.value_split hs hc (mem_insert_self i S),erase_insert hi,sum_insert hi,add_comm,
      ih h ((card_le_card (subset_insert _ _)).trans hc)]

theorem split (ha : Good E m A) : P A = ∑ i ∈ A, atom E m P i := by
  have hh := T.value_sum ha.1 ha.2.le
  rwa [T.value_eq ha ha (inter_self _), T.F.1 A ha] at hh

end Tight
end
end RankGap.Kneser
