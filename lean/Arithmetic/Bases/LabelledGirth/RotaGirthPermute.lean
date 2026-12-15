import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef
import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Data.Fintype.Perm

/-!
# Row permutations with prescribed fixed positions

A uniformly permuted free position is uniform on the free part of its row.
The proof uses transpositions and avoids counting permutations. In the application,
every row meeting the target set has a free position in the specified column.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

variable {α ι : Type*}

lemma sum_bit_set [Fintype α] (S : Set α) : (∑ x, bit (x ∈ S)) = (S.ncard : ℝ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  simp [bit]

lemma Layout.sum_bit [Fintype α] [Fintype ι] {c : α → ι} {A : ι → ι → α}
    (hA : Layout c A) (S : Set α) :
    (∑ i, ∑ k, bit (A i k ∈ S)) = (S.ncard : ℝ) := by
  rw [← sum_bit_set]
  have h := Fintype.sum_bijective (Function.uncurry A) hA.1
    (fun z ↦ bit (A z.1 z.2 ∈ S)) (fun x ↦ bit (x ∈ S)) (fun _ ↦ rfl)
  rwa [Fintype.sum_prod_type] at h

lemma Law.avg_const_mul {Ω : Type*} [Fintype Ω] (μ : Law Ω) (r : ℝ) (f : Ω → ℝ) :
    μ.avg (fun w ↦ r * f w) = r * μ.avg f := by
  simp_rw [mul_comm r]
  exact μ.avg_mul_const f r

lemma perm_marginal [Fintype ι] [DecidableEq ι] (x : ι) (f : ι → ℝ) :
    (Fintype.card ι : ℝ) * (Law.uniform (Equiv.Perm ι)).avg (fun σ ↦ f (σ x)) =
      ∑ y, f y := by
  let μ := Law.uniform (Equiv.Perm ι)
  have he (y : ι) : μ.avg (fun σ ↦ f (σ x)) = μ.avg (fun σ ↦ f (σ y)) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ ?_
    intro σ
    change (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * f (σ x) =
      _ * f ((σ * Equiv.swap x y) y)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rfl
  calc
    _ = ∑ _y : ι, μ.avg (fun σ ↦ f (σ x)) := by simp [μ]
    _ = ∑ y, μ.avg (fun σ ↦ f (σ y)) := sum_congr rfl (fun y _ ↦ he y)
    _ = μ.avg (fun σ ↦ ∑ y, f (σ y)) := (μ.avg_sum univ (fun y σ ↦ f (σ y))).symm
    _ = _ := by simp only [Equiv.sum_comp, Law.avg_const]

abbrev Free (P : ι → ι → Prop) (i : ι) := {k : ι // ¬ P i k}

abbrev Shuffles (P : ι → ι → Prop) := ∀ i, Equiv.Perm (Free P i)

def shuffleLaw [Fintype ι] [DecidableEq ι] (P : ι → ι → Prop) : Law (Shuffles P) :=
  Law.indep fun i ↦ Law.uniform (Equiv.Perm (Free P i))

namespace PlantedData

variable {n d a p : ℕ} {M : Matroid α} {c : α → ι} (D : PlantedData n d a p M c)

def shuffled (σ : Shuffles D.P) : PlantedData n d a p M c where
  F := D.F
  Z := D.Z
  A i j := D.A i (Equiv.Perm.ofSubtype (σ i) j)
  P := D.P
  closed := D.closed
  high := D.high
  spread := D.spread
  size := D.size
  layout := by
    refine ⟨?_, fun i j ↦ D.layout.2 i _⟩
    exact D.layout.1.comp (Equiv.prodCongrRight fun i ↦ Equiv.Perm.ofSubtype (σ i)).bijective
  thin := D.thin
  planted := by
    intro j
    convert D.planted j using 1
    ext x
    apply exists_congr
    intro i
    exact and_congr_right fun hi ↦ by
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (σ i) (not_not.mpr hi)]
  labelled := by
    intro i k h j
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem (σ i) (not_not.mpr h)]
    exact D.labelled i k h j
  forbidden := D.forbidden

lemma free_at {i j k : ι} {Y : Set α} (hY : Y ⊆ D.F j \ D.Z j)
    (h : D.A i k ∈ Y) : ¬ D.P i j ∧ ¬ D.P i k :=
  ⟨fun hp ↦ (hY h).2 (D.forbidden i j hp _ (D.layout.2 i k)),
   fun hp ↦ (hY h).2 (D.labelled i k hp j)⟩

variable [Fintype ι] [DecidableEq ι]

def rowChance (i j : ι) (Y : Set α) : ℝ :=
  (Law.uniform (Equiv.Perm (Free D.P i))).avg
    (fun σ ↦ bit (D.A i (Equiv.Perm.ofSubtype σ j) ∈ Y))

lemma rowChance_le (i j : ι) (Y : Set α) : D.rowChance i j Y ≤ 1 :=
  Law.avg_le_const _ fun _ ↦ bit_le_one _

lemma rowChance_nonneg (i j : ι) (Y : Set α) : 0 ≤ D.rowChance i j Y :=
  Law.const_le_avg _ fun _ ↦ bit_nonneg _

lemma rowChance_bound (hι : Fintype.card ι = n) (i j : ι) (Y : Set α)
    (hY : Y ⊆ D.F j \ D.Z j) :
    (∑ k, bit (D.A i k ∈ Y)) ≤ (n : ℝ) * D.rowChance i j Y := by
  by_cases hP : D.P i j
  · have he (k : ι) : bit (D.A i k ∈ Y) = 0 :=
      bit_of_false fun h ↦ (D.free_at hY h).1 hP
    simp only [he, sum_const_zero]
    exact mul_nonneg (by positivity) (D.rowChance_nonneg i j Y)
  let f (k : ι) := bit (D.A i k ∈ Y)
  have he : (∑ k, f k) = ∑ k : Free D.P i, f k := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ ¬ D.P i k) f]
    apply add_eq_left.mpr
    exact sum_eq_zero fun k _ ↦ bit_of_false fun h ↦ k.2 (D.free_at hY h).2
  have hcard : Fintype.card (Free D.P i) ≤ n :=
    (Fintype.card_subtype_le _).trans_eq hι
  calc
    _ = ∑ k : Free D.P i, f k := he
    _ = (Fintype.card (Free D.P i) : ℝ) * D.rowChance i j Y := by
      rw [← perm_marginal (⟨j,hP⟩ : Free D.P i) (fun k ↦ f k)]
      unfold rowChance
      refine congrArg (_ * ·) ?_
      apply Law.avg_congr
      intro σ
      rw [Equiv.Perm.ofSubtype_apply_of_mem σ hP]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (D.rowChance_nonneg i j Y)

variable [Fintype α]

lemma shuffle_bound (hι : Fintype.card ι = n) (hn : 0 < n) (j : ι) (Y : Set α)
    (hY : Y ⊆ D.F j \ D.Z j) (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (shuffleLaw D.P).avg (fun σ ↦ ∏ i, (1 - w * bit ((D.shuffled σ).A i j ∈ Y))) ≤
      Real.exp (-w * Y.ncard / n) := by
  let f (i : ι) (σ : Equiv.Perm (Free D.P i)) :=
    1 - w * bit (D.A i (Equiv.Perm.ofSubtype σ j) ∈ Y)
  have he (i : ι) : (Law.uniform (Equiv.Perm (Free D.P i))).avg (f i) =
      1 - w * D.rowChance i j Y := by
    unfold f
    rw [Law.avg_sub, Law.avg_const, Law.avg_const_mul]
    rfl
  have hs : (Y.ncard : ℝ) ≤ (n : ℝ) * ∑ i, D.rowChance i j Y := by
    rw [← D.layout.sum_bit Y, mul_sum]
    exact sum_le_sum fun i _ ↦ D.rowChance_bound hι i j Y hY
  calc
    _ = ∏ i, (Law.uniform (Equiv.Perm (Free D.P i))).avg (f i) :=
      Law.avg_indep _ f
    _ = ∏ i, (1 - w * D.rowChance i j Y) := prod_congr rfl fun i _ ↦ he i
    _ ≤ ∏ i, Real.exp (-w * D.rowChance i j Y) := by
      apply prod_le_prod
      · intro i _
        exact sub_nonneg.mpr (mul_le_one₀ hw.2 (D.rowChance_nonneg i j Y)
          (D.rowChance_le i j Y))
      · intro i _
        linarith only [Real.add_one_le_exp (-w * D.rowChance i j Y)]
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, le_div_iff₀ (by positivity : (0:ℝ) < n)]
      linarith only [mul_le_mul_of_nonneg_left hs hw.1]

end PlantedData
end Rota.Girth
