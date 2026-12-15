import Arithmetic.Bases.LabelledGirth.RotaGirthFreeze

/-!
# The visible set

After the row permutations and the outer marks have been fixed, every label
in the visible set is movable regardless of the inner marks. The available
number of visible labels suffices for the counting lemma.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

variable {α ι : Type*} {n d a b p s₀ : ℕ} {t : ℝ}

lemma Params.apos (h : Params n d a b p s₀ t) : 0 < a := by have := h.a_ge; omega
lemma Params.npos (h : Params n d a b p s₀ t) : 0 < n := by have := h.n_ge; omega

namespace PlantedData

variable {M : Matroid α} {c : α → ι} (D : PlantedData n d a p M c)

def visible (B : Mask ι) (j : ι) : Set α :=
  (D.F j \ D.Z j) ∩ movable D.A (fun i k ↦ B (i,k) = true) j

lemma visible_movable (B C : Mask ι) (j : ι) :
    D.visible B j ⊆ movable D.A (frozen D.P B C) j := by
  rintro _ ⟨hy,i,k,rfl,hj,hk⟩
  obtain ⟨hp,hq⟩ := D.free_at (Y := D.F j \ D.Z j) Set.Subset.rfl hy
  exact ⟨i, k, rfl, fun h ↦ h.elim hp (fun h ↦ hj h.1),
    fun h ↦ h.elim hq (fun h ↦ hk h.1)⟩

variable [Fintype α] [Fintype ι]

private lemma removed (B : Mask ι) (j : ι) :
    ((D.F j \ D.Z j).ncard : ℝ) ≤ ((D.visible B j).ncard : ℝ) +
      (∑ i, ∑ k, bit (B (i,k) = true)) +
      (∑ i, ∑ _k : ι, bit (B (i,j) = true)) := by
  rw [← D.layout.sum_bit, ← D.layout.sum_bit, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  apply le_trans _ ((add_le_add_left (bit_or_le _ _) _).trans_eq (add_assoc _ _ _).symm)
  by_cases hy : D.A i k ∈ D.F j \ D.Z j
  · by_cases hb : B (i,k) = true ∨ B (i,j) = true
    · simpa [hy, hb] using bit_nonneg (D.A i k ∈ D.visible B j)
    have hx : D.A i k ∈ D.visible B j :=
      ⟨hy, i, k, rfl, fun h ↦ hb (Or.inr h), fun h ↦ hb (Or.inl h)⟩
    simp [hy, hx, hb]
  · rw [bit_of_false hy]
    exact add_nonneg (bit_nonneg _) (bit_nonneg _)

omit [Fintype α] in
private lemma threshold_le_of_count (ha : 0 < a) {S : Set α}
    (hc : (a : ℝ) * S.ncard + 7 * (n : ℝ)^2 ≥ (a : ℝ) * (n : ℝ)^2) :
    threshold n a ≤ S.ncard := by
  unfold threshold
  push_cast
  field_simp
  linarith only [hc]

omit [Fintype α] [Fintype ι] in
lemma size_ge (ha : 0 < a) (j : ι) : threshold n a ≤ (D.F j \ D.Z j).ncard := by
  apply threshold_le_of_count ha
  have hs : (a : ℝ) * (D.F j \ D.Z j).ncard + 3 * (n : ℝ)^2 ≥ (a : ℝ) * (n : ℝ)^2 :=
    by exact_mod_cast D.size j
  linarith only [hs, sq_nonneg (n : ℝ)]

lemma visible_ge (hι : Fintype.card ι = n) (ha : 0 < a) {B : Mask ι}
    (hB : Good n a B) (j : ι) : threshold n a ≤ (D.visible B j).ncard := by
  have hc (k : ι) : (a : ℝ) * (∑ i, bit (B (i,k) = true)) ≤ 2 * (n : ℝ) := by
    have he := sum_bit_set {i | B (i,k) = true}
    simp only [Set.mem_setOf_eq] at he
    rw [he]
    exact_mod_cast hB k
  have h₁ : (a : ℝ) * (∑ i, ∑ k, bit (B (i,k) = true)) ≤ 2 * (n : ℝ)^2 := by
    rw [sum_comm, mul_sum]
    apply (sum_le_sum (s := univ) fun k _ ↦ hc k).trans
    simp only [sum_const, card_univ, hι, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h₂ : (a : ℝ) * (∑ i, ∑ _k : ι, bit (B (i,j) = true)) ≤ 2 * (n : ℝ)^2 := by
    rw [sum_comm, mul_sum]
    apply (sum_le_sum (s := (univ : Finset ι)) fun _ _ ↦ hc j).trans
    simp only [sum_const, card_univ, hι, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hs : (a : ℝ) * (D.F j \ D.Z j).ncard + 3 * (n : ℝ)^2 ≥ (a : ℝ) * (n : ℝ)^2 :=
    by exact_mod_cast D.size j
  apply threshold_le_of_count ha
  linarith only [hs, h₁, h₂,
    mul_le_mul_of_nonneg_left (D.removed B j) (show 0 ≤ (a:ℝ) by positivity)]

end PlantedData
end Rota.Girth
