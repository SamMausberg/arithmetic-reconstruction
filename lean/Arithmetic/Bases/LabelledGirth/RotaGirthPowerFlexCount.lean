import Arithmetic.Bases.LabelledGirth.RotaGirthPowerMass

/-! # Bounding inflexible positions by incidence counting -/
noncomputable section
namespace Rota.Girth.Pivot
open Set
open scoped Classical

def flex {α ι : Type*} (M : Matroid α) (X : ι → ι → α) (n : ℕ) (j i : ι) : Prop :=
  active M X j i ∨ Sparse n (face M X j i)

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {X : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}

private lemma incidence (R : ι → Set α) (T : Set ι) (h : ∀ x, {i | x ∈ R i}.ncard ≤ d)
    (hs : ∀ i ∈ T, n^2 ≤ 9*(R i).ncard) :
    T.ncard * n^2 ≤ 9 * (Fintype.card α * d) := by
  have hg : ∑ i, (R i).ncard ≤ Fintype.card α * d := by
    simp_rw [count_sum (R _)]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : α, d := Finset.sum_le_sum fun x _ ↦ by
        simpa only [count_sum {i | x ∈ R i}, mem_setOf_eq] using h x
      _ = _ := by simp
  rw [← sum_if_mem T]
  refine le_trans ?_ (Nat.mul_le_mul_left 9 hg)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact hs _ ‹_›
  · exact Nat.zero_le _

lemma Setup.nonflex_count (h : Large M P n d) (he : Fintype.card α = n ^ 2)
    (hX : Layout c X) (j : ι) : {i | ¬ flex M X n j i}.ncard ≤ 9 * d := by
  by_cases hb : M.IsBase (col X j)
  · let R (i : ι) := face M X j i \ col X j
    let T := {i | ¬ flex M X n j i}
    have hR (x : α) : {i | x ∈ R i}.ncard ≤ d := by
      by_cases hx : x ∈ col X j
      · simp [R,hx]
      exact (Set.ncard_le_ncard (fun _ hi ↦ hi.1)).trans (h.omissions hb hx)
    have hs (i : ι) (hi : i ∈ T) : n^2 ≤ 9*(R i).ncard := by
      have h₁ : n^2 ≤ 8 * (face M X j i).ncard :=
        le_of_not_gt fun hh ↦ hi (Or.inr hh)
      have h₂ : face M X j i ⊆ R i ∪ col X j := by
        intro x hx
        by_cases hx' : x ∈ col X j
        · exact Or.inr hx'
        exact Or.inl ⟨hx,hx'⟩
      have h₃ := (Set.ncard_le_ncard h₂).trans (Set.ncard_union_le _ _)
      rw [col, Set.ncard_range_of_injective (layout_inj hX j), Nat.card_eq_fintype_card,
        h.rows] at h₃
      have h₄ : 72*n ≤ n^2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by have := h.big_n; omega)
      omega
    have hc := incidence R T hR hs
    rw [he, Nat.mul_comm (n^2), ← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (pow_pos h.size.npos _)
  · have hsub : {i | ¬ flex M X n j i} ⊆ {i | ¬ active M X j i} :=
      fun _ hi ha ↦ hi (Or.inl ha)
    exact ((Set.ncard_le_ncard hsub).trans (h.inactive hX hb).le).trans (by omega)

end Rota.Girth.Pivot
