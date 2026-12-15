import Arithmetic.Bases.Types.RotaDenseMixDef
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Rounding real weights with exact total

Each family may be rounded independently. In particular the same
template weight may be rounded in different ways at different points.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

variable {ι : Type*} {n s k h N f : ℕ} {w : ℝ}

lemma round_sum (X : Finset ι) (r : ι → ℝ) {n : ℕ} (hr : ∀ i ∈ X, 0 ≤ r i)
    (hs : ∑ i ∈ X, r i = (n : ℝ)) :
    ∃ z : ι → ℕ, ∑ i ∈ X, z i = n ∧ ∀ i ∈ X, |(z i : ℝ) - r i| ≤ 1 := by
  let p (i : ι) := ⌊r i⌋₊
  have h1 : ∑ i ∈ X, p i ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum,←hs]
    exact sum_le_sum fun i hi ↦ Nat.floor_le (hr i hi)
  have h2 : n ≤ (∑ i ∈ X, p i) + X.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hh := sum_le_sum (s := X) (fun i _ ↦ (Nat.lt_floor_add_one (r i)).le)
    rw [hs,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
    rw [Nat.cast_add,Nat.cast_sum]
    exact hh
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq
    (s := X) (n := n - ∑ i ∈ X, p i) (by omega)
  refine ⟨fun i ↦ p i + if i ∈ T then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,←card_filter,filter_mem_eq_inter,inter_eq_right.mpr hT,ht,
      Nat.add_sub_of_le h1]
  · intro i hi
    have hh : (p i : ℝ) ≤ r i := Nat.floor_le (hr i hi)
    have hh' : r i < (p i : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases h : i ∈ T <;> simp only [h,↓reduceIte,Nat.cast_add,Nat.cast_zero,
      Nat.cast_one,abs_le] <;> constructor <;> linarith

lemma both_close (hs : 0 < s) (hsn : s ≤ n) (hf : |(f : ℝ) - w| ≤ 1)
    (hN : |(N : ℝ) - (n : ℝ)*w/s| ≤ 1) : Nat.dist (n*f) (s*N) ≤ 2*n := by
  obtain ⟨h1,h2⟩ := abs_le.mp hf
  obtain ⟨h3,h4⟩ := abs_le.mp hN
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have h1' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  have h3' := mul_le_mul_of_nonneg_right h3 hs'.le
  have h4' := mul_le_mul_of_nonneg_right h4 hs'.le
  rw [sub_mul,div_mul_cancel₀ _ hs'.ne'] at h3' h4'
  have hlo : n*f ≤ s*N + 2*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith
  have hhi : s*N ≤ n*f + 2*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith
  unfold Nat.dist
  omega

lemma many_of_close (hs : 0 < s) (hn : 6*k*h ≤ n) (hw : (s : ℝ) ≤ 2*k*h*w)
    (hN : |(N : ℝ) - (n : ℝ)*w/s| ≤ 1) : n ≤ 3*k*h*N := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hw' : (n : ℝ) ≤ 2*k*h*((n : ℝ)*w/s) := by
    rw [←mul_div_assoc,(le_div_iff₀ hs')]
    exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)).trans_eq (by ring)
  have h1 : (n : ℝ)*w/s ≤ N + (1 : ℝ) := by
    linarith [(abs_le.mp hN).1]
  have h2 := hw'.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : n ≤ 2*k*h*(N+1) := by exact_mod_cast h2
  rw [mul_add,mul_one] at h3
  rw [show 2*k*h*N = 2*(k*h*N) from by ring, show 2*k*h = 2*(k*h) from by ring] at h3
  rw [show 6*k*h = 6*(k*h) from by ring] at hn
  rw [show 3*k*h*N = 3*(k*h*N) from by ring]
  omega

end Rota.Dense
