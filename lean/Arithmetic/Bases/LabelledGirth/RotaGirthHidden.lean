import Arithmetic.Bases.LabelledGirth.RotaGirthVisible

/-!
# Controlling large hidden complements

A bit in the target column is charged the full mass of its row. Every other
bit is charged for its own label only. These charges are at most one after
normalization, and their sum is at most twice the normalized complement size.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {n d a b p : ℕ}

namespace PlantedData
variable {M : Matroid α} {c : α → ι} (D : PlantedData n d a p M c)

def charge (j : ι) (Y : Set α) (z : ι × ι) : ℝ :=
  (if z.2 = j then ∑ k, bit (D.A z.1 k ∈ Y) else bit (D.A z.1 z.2 ∈ Y)) / n

lemma charge_unit (hι : Fintype.card ι = n) (hn : 0 < n) (j : ι) (Y : Set α) (z : ι × ι) :
    D.charge j Y z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine div_nonneg ?_ (by positivity)
    split
    · exact sum_nonneg fun _ _ ↦ bit_nonneg _
    · exact bit_nonneg _
  · apply div_le_one_of_le₀ _ (by positivity)
    split
    · apply (sum_le_sum (s := univ) fun k _ ↦ bit_le_one (D.A z.1 k ∈ Y)).trans
      simp [hι]
    · exact (bit_le_one _).trans (by exact_mod_cast hn)

def chargedAt (j : ι) (Y : Set α) (C : Mask ι) (i k : ι) : ℝ :=
  (if C (i,j) then bit (D.A i k ∈ Y) else 0) +
    (if k ≠ j ∧ C (i,k) = true then bit (D.A i k ∈ Y) else 0)

lemma charge_eq (hn : 0 < n) (j : ι) (Y : Set α) (C : Mask ι) :
    (n : ℝ) * weight (D.charge j Y) C = ∑ i, ∑ k, D.chargedAt j Y C i k := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [weight, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  let f (k : ι) := bit (D.A i k ∈ Y)
  let r (k : ι) := if k = j then (if C (i,j) then ∑ l, f l else 0) else 0
  let s (k : ι) := if k ≠ j ∧ C (i,k) = true then f k else 0
  have hr : ∑ k, r k = ∑ k, if C (i,j) then f k else 0 := by
    rw [sum_eq_single j]
    · cases h : C (i,j) <;> simp [r,h]
    · intro k _ hk
      simp [r,hk]
    · simp
  rw [mul_sum]
  calc
    _ = ∑ k, (r k + s k) := by
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases h : k = j
      · subst k
        cases hC : C (i,j) <;> simp [charge, f, r, s, hC, mul_div_cancel₀ _ hn']
      · cases hC : C (i,k) <;> simp [charge, f, r, s, hC, h, mul_div_cancel₀ _ hn']
    _ = _ := by
      rw [sum_add_distrib, hr, ← sum_add_distrib]
      rfl

variable [Fintype α]

lemma charge_sum (hn : 0 < n) (j : ι) (Y : Set α) :
    ∑ z, D.charge j Y z ≤ 2 * (Y.ncard : ℝ) / n := by
  have he := D.charge_eq hn j Y (fun _ ↦ true)
  simp only [weight, ↓reduceIte] at he
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n), mul_comm, he, ← D.layout.sum_bit,
    mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  simp only [chargedAt, ↓reduceIte, and_true]
  split <;> linarith only [bit_nonneg (D.A i k ∈ Y)]

omit [Fintype α] [Fintype ι] in
lemma pointwise (j : ι) (Y : Set α) (hY : Y ⊆ D.F j \ D.Z j) (B C : Mask ι)
    (i k : ι) :
    bit (D.A i k ∈ Y) ≤ bit (D.A i k ∈ Y ∩ movable D.A (frozen D.P B C) j) +
      D.chargedAt j Y C i k := by
  let L := D.A i k ∈ Y ∩ movable D.A (frozen D.P B C) j
  have hn : 0 ≤ bit L := bit_nonneg _
  by_cases h : D.A i k ∈ Y
  · obtain ⟨hp,hq⟩ := D.free_at hY h
    by_cases hj : C (i,j) = true
    · unfold chargedAt
      rw [if_pos hj]
      split <;> linarith only [hn, bit_nonneg (D.A i k ∈ Y)]
    by_cases hk : C (i,k) = true
    · have hne : k ≠ j := by rintro rfl; contradiction
      simp only [chargedAt, if_neg hj, if_pos (And.intro hne hk)]
      linarith only [hn]
    have hl : L := ⟨h,i,k,rfl,fun hf ↦ hf.elim hp (fun hb ↦ hj hb.2),
      fun hf ↦ hf.elim hq (fun hb ↦ hk hb.2)⟩
    change _ ≤ bit L + _
    simp [chargedAt, hj, hk, hl, h]
  · unfold chargedAt
    simp only [bit_of_false h, ite_self, add_zero]
    exact hn

lemma hidden (hn : 0 < n) (ha : 0 < a) (j : ι) (Y : Set α)
    (hY : Y ⊆ D.F j \ D.Z j) (B C : Mask ι)
    (h : a * (Y ∩ movable D.A (frozen D.P B C) j).ncard + Y.ncard ≤ a * Y.ncard) :
    (Y.ncard : ℝ) / (a * n : ℝ) ≤ weight (D.charge j Y) C := by
  let R := Y ∩ movable D.A (frozen D.P B C) j
  have hc : (Y.ncard : ℝ) ≤ R.ncard + (n : ℝ) * weight (D.charge j Y) C := by
    rw [← D.layout.sum_bit, ← D.layout.sum_bit, D.charge_eq hn, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ ↦ D.pointwise j Y hY B C i k
  have hm : (a : ℝ) * R.ncard + Y.ncard ≤ (a : ℝ) * Y.ncard := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < a * n)]
  linarith only [mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ a by positivity), hm]

lemma hidden_bound (hι : Fintype.card ι = n) (hn : 0 < n) (ha : 0 < a)
    (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) (j : ι) (Y : Set α)
    (hY : Y ⊆ D.F j \ D.Z j) (B : Mask ι) :
    (marks (ι × ι) hb).prob (fun C ↦ a * (Y ∩ movable D.A (frozen D.P B C) j).ncard +
      Y.ncard ≤ a * Y.ncard) ≤
      Real.exp ((2 * Real.exp t / (b : ℝ) - t / a) * Y.ncard / n) :=
  ((marks (ι × ι) hb).prob_mono fun C ↦ D.hidden hn ha j Y hY B C).trans
    (mark_tail_large hb _ (D.charge_unit hι hn j Y) _ (D.charge_sum hn j Y) t ht)

end PlantedData
end Rota.Girth
