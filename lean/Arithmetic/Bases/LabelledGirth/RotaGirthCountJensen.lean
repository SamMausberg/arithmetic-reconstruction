import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Incidence moments for dense families

The moment is the total number of incidences of labels with ordered tuples of
sets, with repetitions. Keeping only the moment avoids an auxiliary type of tuples.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Girth.Count

variable {α : Type*} [Fintype α]

/-- Number of sets of a finite family containing one label. -/
def degree (L : Finset (Set α)) (x : α) : ℕ := (L.filter (x ∈ ·)).card

/-- Incidence moment restricted to the labels in `Q`. -/
def moment (L : Finset (Set α)) (Q : Set α) (k : ℕ) : ℕ :=
  ∑ x ∈ Q.toFinset, degree L x ^ k

omit [Fintype α] in
theorem degree_le (L : Finset (Set α)) (x : α) : degree L x ≤ L.card :=
  card_filter_le _ _

theorem sum_degree_mul (L : Finset (Set α)) (Q : Set α) (f : α → ℕ) :
    ∑ x ∈ Q.toFinset, degree L x * f x =
      ∑ H ∈ L, ∑ x ∈ (Q ∩ H).toFinset, f x := by
  simp_rw [degree, card_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun H _ ↦ ?_
  have hf : (Q ∩ H).toFinset = Q.toFinset.filter (· ∈ H) := by
    ext x
    simp
  rw [hf, sum_filter]
  exact sum_congr rfl fun x _ ↦ by split <;> simp

theorem sum_degree (L : Finset (Set α)) (Q : Set α) :
    ∑ x ∈ Q.toFinset, degree L x = ∑ H ∈ L, (Q ∩ H).ncard := by
  simpa [Set.ncard_eq_toFinset_card'] using sum_degree_mul L Q (fun _ ↦ 1)

theorem moment_succ (L : Finset (Set α)) (Q : Set α) (r : ℕ) :
    moment L Q (r + 1) = ∑ H ∈ L, moment L (Q ∩ H) r := by
  simp only [moment, pow_succ']
  refine (sum_degree_mul L Q (fun x ↦ degree L x ^ r)).trans ?_
  refine sum_congr rfl fun H _ ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

theorem moment_le (L : Finset (Set α)) (Q : Set α) (r : ℕ) :
    moment L Q r ≤ Q.ncard * L.card ^ r := by
  rw [Set.ncard_eq_toFinset_card']
  simpa [moment] using sum_le_card_nsmul Q.toFinset (fun x ↦ degree L x ^ r)
    (L.card ^ r) (fun x _ ↦ Nat.pow_le_pow_left (degree_le L x) r)

private theorem scale_jensen {n d s : ℕ} {q c : ℝ}
    (hs : (s : ℝ) < q) (hq : q ≤ c)
    (hj : 2 * (n : ℝ) ≤ q * (1 - s / q) ^ (d + 1)) :
    2 * (n : ℝ) * c ^ d ≤ (c - s) ^ (d + 1) := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  have hc0 : 0 < c := hq0.trans_le hq
  have h1 : 0 ≤ 1 - (s : ℝ) / q := sub_nonneg.mpr ((div_le_one hq0).mpr hs.le)
  have h2 : 1 - (s : ℝ) / q ≤ 1 - s / c :=
    sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq0 hq) 1
  have h3 := hj.trans <| mul_le_mul hq (pow_le_pow_left₀ h1 h2 (d + 1))
    (pow_nonneg h1 _) hc0.le
  calc
    _ ≤ c * (1 - (s : ℝ) / c) ^ (d + 1) * c ^ d :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hc0.le _)
    _ = ((1 - (s : ℝ) / c) * c) ^ (d + 1) := by rw [mul_pow, pow_succ c]; ring
    _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hc0.ne']

/-- Lower bound from the power mean inequality and an omission bound per set. -/
theorem moment_lower (L : Finset (Set α)) (Q : Set α) {n d s : ℕ} {q : ℝ}
    (hs : (s : ℝ) < q) (hq : q ≤ (Q.ncard : ℝ))
    (hj : 2 * (n : ℝ) ≤ q * (1 - s / q) ^ (d + 1))
    (homit : ∀ H ∈ L, (Q \ H).ncard ≤ s) :
    2 * n * L.card ^ (d + 1) ≤ moment L Q (d + 1) := by
  have hsc : s < Q.ncard := by exact_mod_cast hs.trans_le hq
  have hscale : 2 * n * Q.ncard ^ d ≤ (Q.ncard - s) ^ (d + 1) := by
    have h := scale_jensen hs hq hj
    rw [← Nat.cast_sub hsc.le] at h
    exact_mod_cast h
  have hdeg : (Q.ncard - s) * L.card ≤ ∑ x ∈ Q.toFinset, degree L x := by
    rw [sum_degree, mul_comm]
    calc
      _ = ∑ _H ∈ L, (Q.ncard - s) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun H hH ↦ ?_
        have h := homit H hH
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_diff] at h
        rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_inter]
        have := card_sdiff_add_card_inter Q.toFinset H.toFinset
        omega
  have hp : (∑ x ∈ Q.toFinset, degree L x) ^ (d + 1) ≤
      Q.ncard ^ d * moment L Q (d + 1) := by
    rw [Set.ncard_eq_toFinset_card']
    simpa [moment] using
      (pow_sum_le_card_mul_sum_pow (s := Q.toFinset) (f := degree L)
        (fun x _ ↦ Nat.zero_le _) d)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.zero_le s |>.trans_lt hsc) d)
  calc
    Q.ncard ^ d * (2 * n * L.card ^ (d + 1)) =
        (2 * n * Q.ncard ^ d) * L.card ^ (d + 1) := by ring
    _ ≤ (Q.ncard - s) ^ (d + 1) * L.card ^ (d + 1) := Nat.mul_le_mul_right _ hscale
    _ = ((Q.ncard - s) * L.card) ^ (d + 1) := (mul_pow _ _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_left hdeg _).trans hp

end Rota.Girth.Count
