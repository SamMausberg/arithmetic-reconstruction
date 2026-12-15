import Arithmetic.Bases.RepeatedPoints.RotaFullPool

/-! Payments for lost light labels in a shrinking step. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning.Zone
open Set Girth
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} {Z : Zone β ι n d L h k m} {F : Fin L → Set β}
  {D : ι → Set β} {r : Fin L} {i : ι} {G : Set β}

variable {E : ι → Set β} {q : ℕ}

lemma extra_faults {a : Fin L} (hi : i ∈ Z.A F D a) (r : Fin L) (G : Set β) (E : ι → Set β) :
    Z.faults (Function.update F r G) E a i ⊆
      (Z.faults F D a i ∪ (E i \ D i)) ∪ (if a = r then Z.T F D r i \ G else ∅) := by
  rintro p ⟨hp,hh,hg|he⟩
  · by_cases hf : p ∈ F a
    · by_cases hd : p ∈ D i
      · exact .inl (.inl ⟨hp,hh,.inr hd⟩)
      have ha : a = r := by
        by_contra hn
        exact hg (by simpa [hn] using hf)
      subst a
      right
      rw [if_pos rfl]
      exact ⟨(mem_pool hi).mpr ⟨hp,hf,fun h => hh (Z.par.ultra_heavy _ h),
        fun h => hh h.1,hd⟩,by simpa using hg⟩
    exact .inl (.inl ⟨hp,hh,.inl hf⟩)
  by_cases hd : p ∈ D i
  · exact .inl (.inl ⟨hp,hh,.inr hd⟩)
  exact .inl (.inr ⟨he,hd⟩)

lemma cap_step (r : Fin L) (G : Set β) (h : (E i \ D i).ncard ≤ q) (a : Fin L)
    (hi : i ∈ Z.active a) :
    min (price n k) (Z.faults (Function.update F r G) E a i).ncard ≤
      min (price n k) (Z.faults F D a i).ncard + q +
        (if a = r then (Z.T F D r i \ G).ncard else 0) := by
  by_cases hn : (Z.faults F D a i).ncard < price n k
  · have hh := ((ncard_le_ncard (extra_faults (show i ∈ Z.A F D a from ⟨hi,hn⟩) r G E)).trans
      (ncard_union_le _ _)).trans (Nat.add_le_add_right (ncard_union_le _ _) _)
    by_cases he : a = r
    · rw [if_pos he] at hh ⊢
      omega
    rw [if_neg he,ncard_empty] at hh
    omega
  omega

lemma row_step (Z : Zone β ι n d L h k m) (r : Fin L) (G : Set β)
    (h : ∀ i, (E i \ D i).ncard ≤ q) (a : Fin L) :
    Z.rowCost (Function.update F r G) E a ≤ Z.rowCost F D a + n*q +
      (if a = r then loss (Z.T F D r) G else 0) := by
  have ht : (Z.active a).toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans_eq Z.input.rows
  apply (Finset.sum_le_sum (s := (Z.active a).toFinset)
    (fun i hi => cap_step r G (h i) a (mem_toFinset.mp hi))).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
  apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  by_cases he : a = r
  · simp only [if_pos he]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp [he]

lemma row_total_step (Z : Zone β ι n d L h k m) (r : Fin L) (G : Set β)
    (h : ∀ i, (E i \ D i).ncard ≤ q) :
    ∑ a, Z.rowCost (Function.update F r G) E a ≤
      (∑ a, Z.rowCost F D a) + (L * (n*q) + loss (Z.T F D r) G) := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => row_step Z r G h a)).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,add_assoc]
  exact le_rfl

end Rota.Full.Pruning.Zone
