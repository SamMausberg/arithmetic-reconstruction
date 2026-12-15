import Arithmetic.Bases.Packing.RotaPackFamily
import Arithmetic.Bases.Binary.RotaBinaryMatroid
import Arithmetic.Bases.LabelledGirth.RotaGirthRank

/-! Disjoint spanning sets in a flat interval, with no assumption
that occurrences are distinct in the surrounding arrangement. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Girth Set Binary
variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β}
  {Y Z U : Set β}

omit [Fintype β] in
lemma include_cl (hM : M.E = univ) (A : Set β) : A ⊆ M.closure A :=
  M.subset_closure _ (by rw [hM]; exact subset_univ _)

omit [Fintype β] in
lemma close_le (h : Closed M Z) {A : Set β} (ha : A ⊆ Z) : M.closure A ⊆ Z :=
  (M.closure_subset_closure ha).trans (le_of_eq h)

lemma equal_flat (hM : M.E = univ) (hy : Closed M Y) (hs : Y ⊆ Z)
    (he : rk M Z ≤ rk M Y) : Y = Z := by
  by_contra hn
  exact he.not_gt (rk_strict_of_closed hM hy
    ⟨hs,fun h => hn (Subset.antisymm hs h)⟩)

lemma rank_sub (M : Matroid β) (A B : Set β) :
    rk M (A ∩ B) + rk M (A ∪ B) ≤ rk M A + rk M B := by
  have h := (ofMatroid M).sub A.toFinset B.toFinset
  simpa only [ofMatroid,Finset.coe_inter,Finset.coe_union,Set.coe_toFinset,rk] using h

lemma contract_value (M : Matroid β) (Y : Set β) (A : Finset β) :
    (ofMatroid M).contract Y.toFinset A + rk M Y = rk M (Y ∪ A) := by
  simpa only [ofMatroid,Finset.coe_union,Set.coe_toFinset,rk] using
    (ofMatroid M).contract_add Y.toFinset A

theorem layer_pack (hM : M.E = univ) (hz : Closed M Z) (hyz : Y ⊆ Z) (hu : U ⊆ Z)
    (hc : ∀ G, Closed M G → Y ⊆ G → G ⊆ Z →
      Fintype.card ι * (rk M Z - rk M G) ≤ (U \ G).ncard) :
    ∃ P : ι → Set β, (∀ a, P a ⊆ U) ∧ Pairwise (fun a b => Disjoint (P a) (P b)) ∧
      ∀ a, (P a).ncard ≤ rk M Z - rk M Y ∧ M.closure (Y ∪ P a) = Z := by
  let R := (ofMatroid M).contract Y.toFinset
  let I := U.toFinset
  have hI : (I : Set β) = U := coe_toFinset _
  have hl (J : Finset β) (hJ : J ⊆ I) : Y ∪ (J : Set β) ⊆ Z :=
    union_subset hyz ((Finset.coe_subset.mpr hJ).trans (hI.subset.trans hu))
  have hm (J : Finset β) (hJ : J ⊆ I) : R J + rk M Y ≤ rk M Z :=
    (contract_value M Y J).le.trans (rk_mono M (hl J hJ))
  have hh (J : Finset β) (hJ : J ⊆ I) :
      J.card + Fintype.card ι * (rk M Z - rk M Y) ≤ I.card + Fintype.card ι * R J := by
    let G := M.closure (Y ∪ (J : Set β))
    have hg : Y ∪ (J : Set β) ⊆ G := include_cl hM _
    have hh := hc G (closed_closure _ _) (subset_union_left.trans hg) (close_le hz (hl J hJ))
    have he : rk M G = R J + rk M Y :=
      (rk_closure _ _).trans (contract_value _ _ _).symm
    have hb : U \ G ⊆ U \ (J : Set β) := diff_subset_diff_right (subset_union_right.trans hg)
    have hd : (U \ G).ncard + J.card ≤ I.card := by
      have ht := ncard_diff_add_ncard_of_subset (show (J : Set β) ⊆ U from
        (Finset.coe_subset.mpr hJ).trans hI.subset)
      rw [ncard_coe_finset,← hI,ncard_coe_finset] at ht
      rw [← hI] at hb ⊢
      exact (Nat.add_le_add_right (ncard_le_ncard hb) _).trans_eq ht
    have he' : rk M Z - rk M Y = rk M Z - rk M G + R J := by have := hm J hJ; omega
    rw [he',mul_add]
    omega
  have hp (J : Finset β) (hJ : J ⊆ I) :
      J.card + ∑ _ : ι, R I ≤ I.card + ∑ _ : ι, R J := by
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    have hle : R I ≤ rk M Z - rk M Y := by have := hm I (by rfl); omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _).trans (hh J hJ)
  obtain ⟨P,hs,hdis,hp'⟩ := Rank.pack_family I (fun _ : ι => R) hp
  refine ⟨fun a => P a,fun a => (Finset.coe_subset.mpr (hs a)).trans hI.subset,
    fun a b h => Finset.disjoint_coe.mpr (hdis h),?_⟩
  intro a
  have htt := hh I (by rfl)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  have hb := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left htt) hpos
  have hu' := hm I (by rfl)
  have he := contract_value M Y (P a)
  change R (P a) + rk M Y = _ at he
  rw [(hp' a).2.2] at he
  refine ⟨?_,equal_flat hM (closed_closure _ _) (close_le hz (hl _ (hs a))) ?_⟩
  · rw [ncard_coe_finset,(hp' a).2.1]; omega
  rw [rk_closure]
  change rk M Z ≤ rk M (Y ∪ (P a : Set β))
  omega

end Rota.Full
