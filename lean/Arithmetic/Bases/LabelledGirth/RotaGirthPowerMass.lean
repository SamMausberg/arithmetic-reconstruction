import Arithmetic.Bases.LabelledGirth.RotaGirthLocal
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerDef

/-!
# Counting labels in an array

A sparse set has size below one eighth of the ground set. It has
few labels in many columns, even with up to four columns excluded.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid
open scoped Classical

def Sparse {α : Type*} (n : ℕ) (H : Set α) : Prop := 8 * H.ncard < n ^ 2

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ} {j k : ι}

abbrev Large (M : Matroid α) (P : ι → ι → Prop) (n d : ℕ) : Prop :=
  Setup M P n d 1000 d

omit [Fintype α] in
lemma Setup.big_n (h : Large M P n d) : 100000 ≤ n := by
  have := h.size.dpos
  have := h.size.nbig
  omega

lemma Setup.not_sparse (h : Large M P n d) {H : Set α} (he : Fintype.card α = n ^ 2)
    (hb : (Set.univ \ H).ncard ≤ 14 * d * n) : ¬ Sparse n H := by
  have hs := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ H)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, he] at hs
  have hv := Nat.mul_le_mul_right n h.size.nbig
  unfold Sparse
  nlinarith only [hb, hs, hv]

omit [Fintype α] in
lemma sum_positions (hX : Layout c X) (H : Set α) :
    (∑ k, {i | X i k ∈ H}.ncard) = H.ncard := by
  let z : ι × ι → α := fun u ↦ X u.2 u.1
  have hz : Function.Bijective z := hX.1.comp (Equiv.prodComm ι ι).bijective
  let S : Set (ι × ι) := {u | z u ∈ H}
  have hs : z '' S = H := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    intro hx
    obtain ⟨u, rfl⟩ := hz.2 x
    exact ⟨u, hx, rfl⟩
  have hcard : S.ncard = H.ncard := by rw [← Set.ncard_image_of_injective S hz.1, hs]
  exact (count_prod (fun k i ↦ X i k ∈ H)).symm.trans hcard

omit [Fintype α] in
lemma sum_if_mem (U : Set ι) (m : ℕ) :
    (∑ k, if k ∈ U then m else 0) = U.ncard * m := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.card_filter, count_sum U]

omit [Fintype α] in
/-- A bound of `s` labels in each column except for those in `U`. -/
lemma column_budget {s : ℕ} (hX : Layout c X) (hi : Fintype.card ι = n)
    (H : Set α) (U : Set ι) (h : ∀ k ∉ U, {i | X i k ∈ H}.ncard ≤ s) :
    H.ncard ≤ (U.ncard + s) * n := by
  have hc : ∀ k, {i | X i k ∈ H}.ncard ≤ (if k ∈ U then n else 0) + s := by
    intro k
    by_cases hk : k ∈ U
    · have he := Set.ncard_le_ncard (Set.subset_univ {i | X i k ∈ H})
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hi] at he
      exact he.trans (by simp [hk])
    simpa [hk] using h k hk
  rw [← sum_positions hX H]
  refine (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hc k).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_if_mem, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hi, Nat.add_mul, Nat.mul_comm n s]

omit [Fintype α] in
lemma Setup.light_column (h : Large M P n d) (hX : Layout c X)
    {H : Set α} (hs : Sparse n H) {U : Set ι} (hu : U.ncard ≤ 4) :
    ∃ l ∉ U, 4 * {i | X i l ∈ H}.ncard ≤ n := by
  by_contra hn
  have hl : ∀ l, n ≤ (if l ∈ U then n else 0) + 4 * {i | X i l ∈ H}.ncard := by
    intro l
    by_cases hl : l ∈ U
    · simp [hl]
    have he : n < 4 * {i | X i l ∈ H}.ncard := lt_of_not_ge (fun hle ↦ hn ⟨l,hl,hle⟩)
    simpa [hl] using he.le
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hl l)
  rw [Finset.sum_const, Finset.card_univ, h.rows, smul_eq_mul, Finset.sum_add_distrib,
    sum_if_mem, ← Finset.mul_sum, sum_positions hX] at hsum
  unfold Sparse at hs
  have hb := Nat.mul_le_mul_right n h.big_n
  nlinarith only [hs, hsum, Nat.mul_le_mul_right n hu, hb, h.big_n]

end Rota.Girth.Pivot
