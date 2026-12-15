import Arithmetic.Bases.Types.RotaHomSupply

/-! # A sufficient supply of previously packed bases -/

noncomputable section
namespace Rota.Hall
open Girth Matroid Set
open scoped Classical

variable {α ι σ θ : Type*} [Fintype α] [Fintype ι] [Fintype θ]

omit [Fintype ι] in
lemma flat_supply {M : Matroid α} {D : θ → Set α}
    (hb : ∀ i, M.IsBase (D i)) (hd : ∀ i k, i ≠ k → Disjoint (D i) (D k)) (F : Set α) :
    Fintype.card θ * (M.eRank.toNat - (M.eRk F).toNat) ≤ (M.E \ F).ncard := by
  let U (i : θ) := (D i \ F).toFinset
  have hle (i : θ) : M.eRank.toNat - (M.eRk F).toNat ≤ (U i).card := by
    have he : (D i).ncard = M.eRank.toNat := by
      rw [Set.ncard,(hb i).encard_eq_eRank]
    have hl : (D i ∩ F).ncard ≤ (M.eRk F).toNat := by
      rw [← rk_of_indep ((hb i).indep.subset (Set.inter_subset_left (s := D i) (t := F)))]
      exact rk_mono M Set.inter_subset_right
    have hsum := ncard_inter_add_ncard_diff_eq_ncard (D i) F
    unfold U
    rw [← Set.ncard_eq_toFinset_card']
    omega
  have hp : (↑(Finset.univ : Finset θ) : Set θ).PairwiseDisjoint U := by
    intro i _ k _ hik
    exact Finset.disjoint_left.mpr (fun _ hi hk =>
      Set.disjoint_left.mp (hd _ _ hik) (Set.mem_toFinset.mp hi).1 (Set.mem_toFinset.mp hk).1)
  have hsub : Finset.univ.biUnion U ⊆ (M.E \ F).toFinset := by
    intro x hx
    obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxd,hxf⟩ := Set.mem_toFinset.mp hi
    exact Set.mem_toFinset.mpr ⟨(hb i).subset_ground hxd,hxf⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [← Finset.card_biUnion hp,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hsum
  rw [Set.ncard_eq_toFinset_card']
  exact hsum.trans (Finset.card_le_card hsub)

/-- The bases supplied at different slots need not be disjoint from each
other. Disjointness is assumed only within each slot's supply. -/
theorem supplied_bases (M : ι → Matroid α) (c : α → σ) (m : ℕ)
    (hi : Fintype.card ι ≤ m) (hc : ∀ u, {x | c x = u}.ncard ≤ m)
    (D : ι → θ → Set α) (hn : 2*m ≤ Fintype.card θ)
    (hb : ∀ j i, (M j).IsBase (D j i))
    (hd : ∀ j i k, i ≠ k → Disjoint (D j i) (D j k)) :
    Packing M c := by
  apply supply M c m hi hc
  intro j F _
  exact le_trans (Nat.mul_le_mul_right _ hn) (flat_supply (hb j) (hd j) F)

end Rota.Hall
