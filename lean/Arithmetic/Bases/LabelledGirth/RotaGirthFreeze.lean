import Arithmetic.Bases.LabelledGirth.RotaGirthPermute
import Arithmetic.Bases.LabelledGirth.RotaGirthTail

/-!
# Two independent masks

The outer mask controls the number of frozen positions per column.
The two masks together must miss the forbidden set in the obstructed column.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

variable {α ι : Type*} {n d a b p : ℕ}

abbrev Mask (ι : Type*) := ι × ι → Bool

def Good (n a : ℕ) (B : Mask ι) : Prop :=
  ∀ j, a * {i | B (i,j) = true}.ncard ≤ 2 * n

def frozen (P : ι → ι → Prop) (B C : Mask ι) (i k : ι) : Prop :=
  P i k ∨ (B (i,k) = true ∧ C (i,k) = true)

def Miss (A : ι → ι → α) (B C : Mask ι) (j : ι) (Y : Set α) : Prop :=
  ∀ z : ι × ι, z.2 = j → A z.1 z.2 ∈ Y → ¬ (B z = true ∧ C z = true)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma column_weight (j : ι) (B : Mask ι) :
    weight (fun z ↦ bit (z.2 = j)) B = ({i | B (i,j) = true}.ncard : ℝ) := by
  rw [weight, Fintype.sum_prod_type, ← sum_bit_set]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single j]
  · cases h : B (i,j) <;> simp [bit, h]
  · intro k _ hk
    simp [hk]
  · simp

lemma outer_bad (hι : Fintype.card ι = n) (ha : 0 < a) :
    (marks (ι × ι) ha).prob (fun B ↦ ¬ Good n a B) ≤
      2 * (n : ℝ) * Real.exp (-(n : ℝ) / (4 * a)) := by
  let w (j : ι) (z : ι × ι) := bit (z.2 = j)
  have hs (j : ι) : ∑ z, w j z = (n : ℝ) := by
    have hsum : (∑ k : ι, bit (k = j)) = 1 := by
      rw [sum_eq_single j]
      · simp
      · exact fun k _ hk ↦ bit_of_false hk
      · simp
    simp [w, Fintype.sum_prod_type, hsum, hι]
  let Bad (j : ι) (B : Mask ι) := 2 * (n : ℝ) / a ≤ weight (w j) B
  have hbad (B : Mask ι) (hB : ¬ Good n a B) : ∃ j, Bad j B := by
    obtain ⟨j,hj⟩ := not_forall.mp hB
    refine ⟨j, ?_⟩
    unfold Bad w
    rw [column_weight, div_le_iff₀ (by positivity : (0 : ℝ) < a), mul_comm _ (a : ℝ)]
    exact_mod_cast (lt_of_not_ge hj).le
  apply ((marks (ι × ι) ha).prob_mono hbad).trans
  apply ((marks (ι × ι) ha).prob_exists_le_mul Bad (fun j ↦
    mark_tail_two ha (w j) (fun _ ↦ ⟨bit_nonneg _, bit_le_one _⟩) (hs j))).trans
  rw [hι]
  exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ n by positivity]) (by positivity)

omit [DecidableEq ι] in
lemma frozen_thin {M : Matroid α} {c : α → ι} (D : PlantedData n d a p M c)
    (hbig : 100 * a * d ≤ n) {B : Mask ι} (hB : Good n a B) (C : Mask ι) (j : ι) :
    a * {i | frozen D.P B C i j}.ncard ≤ 3 * n := by
  have hs : {i | frozen D.P B C i j} ⊆ {i | D.P i j} ∪ {i | B (i,j) = true} :=
    fun _ h ↦ h.imp_right And.left
  have he := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  refine (Nat.mul_le_mul_left a he).trans ?_
  rw [Nat.mul_add]
  nlinarith only [hbig, Nat.mul_le_mul_left a (D.thin j), hB j]

lemma pair_avg {κ : Type*} [Fintype κ] [DecidableEq κ] (ha : 0 < a) (hb : 0 < b)
    (R : κ → Prop) :
    (marks κ ha).avg (fun B ↦ (marks κ hb).prob
      (fun C ↦ ∀ z, R z → ¬ (B z = true ∧ C z = true))) =
      ∏ z, (1 - (1 / (a : ℝ) * (1 / (b : ℝ))) * bit (R z)) := by
  let f (z : κ) (u v : Bool) := bit (R z → ¬ (u = true ∧ v = true))
  let g (z : κ) (u : Bool) :=
    (1 - 1 / (b : ℝ)) * f z u false + (1 / (b : ℝ)) * f z u true
  have he (B : κ → Bool) : (marks κ hb).prob
      (fun C ↦ ∀ z, R z → ¬ (B z = true ∧ C z = true)) = ∏ z, g z (B z) := by
    simp only [Law.prob, bit_forall]
    exact mark_avg hb (fun z ↦ f z (B z))
  simp_rw [he]
  rw [mark_avg ha g]
  refine prod_congr rfl fun z _ ↦ ?_
  by_cases hz : R z <;> simp [f, g, hz] 
  ring

lemma miss_avg (ha : 0 < a) (hb : 0 < b) (A : ι → ι → α) (j : ι) (Y : Set α) :
    (marks (ι × ι) ha).avg (fun B ↦ (marks (ι × ι) hb).prob
      (fun C ↦ Miss A B C j Y)) =
      ∏ i, (1 - (1 / (a : ℝ) * (1 / (b : ℝ))) * bit (A i j ∈ Y)) := by
  let R (z : ι × ι) := z.2 = j ∧ A z.1 z.2 ∈ Y
  have he (B C : Mask ι) : Miss A B C j Y ↔ ∀ z, R z → ¬ (B z = true ∧ C z = true) := by
    simp only [Miss, R, and_imp]
  simp_rw [he]
  rw [pair_avg ha hb R, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_eq_single j]
  · simp [R]
  · intro k _ hk
    simp [R, hk]
  · simp

lemma PlantedData.miss_bound [Fintype α] {M : Matroid α} {c : α → ι}
    (D : PlantedData n d a p M c)
    (hι : Fintype.card ι = n) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (j : ι) (Y : Set α) (hY : Y ⊆ D.F j \ D.Z j) (hy : p ≤ Y.ncard) :
    (shuffleLaw D.P).avg (fun σ ↦ (marks (ι × ι) ha).avg
      (fun B ↦ (marks (ι × ι) hb).prob (fun C ↦ Miss (D.shuffled σ).A B C j Y))) ≤
      Real.exp (-(p : ℝ) / (n * a * b : ℝ)) := by
  simp_rw [miss_avg ha hb]
  have hwa : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)
  have hwb : 1 / (b : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)
  apply (D.shuffle_bound hι hn j Y hY _ ⟨by positivity, mul_le_one₀ hwa (by positivity) hwb⟩).trans
  rw [Real.exp_le_exp]
  field_simp
  rw [neg_le_neg_iff]
  exact_mod_cast hy

end Rota.Girth
