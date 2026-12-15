import Mathlib.Probability.Distributions.Poisson
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A counterexample to the shifted exact Rosenthal bound

See Pinelis, *Exact Rosenthal-type bounds*, (16) and the paragraph after
Corollary 1.7. We refute the proposed extension for q = p at p = 9/2.
The shift is an independent fair choice of 5/2 or −5/2. The 300 summands
each take values 1 and −1 with probability 1/600 apiece, and 0 otherwise.

* `ProposedSharpLaw` states the proposed least upper bound.
* `rare_strict` and `poisson_strict` are strict numerical comparisons.
* `expectation_on_words` counts all 600^300 possible input words.
* `proposed_sharp_law_false` is the conclusion, using `iIndepFun` and
  integrals over the product distribution.

For 3 < p < 4, the last section proves the absolute pointwise Fourier
bound in Symmetric.symmetric_integrand. The Poisson comparison, Fourier
inversion, sharpness and asymmetric examples are in paper PM, as is the
argument for all positive budgets and all 4 < p < 5.
-/

open Finset Real ProbabilityTheory

set_option exponentiation.threshold 400

namespace Moments23
noncomputable section

/-! ### The independent shift and independent summands

The two probability spaces keep the shift independent of the entire
family. We integrate in the shift first, on both sides of the inequality.
The Poisson sum below is over every natural number.
-/

open MeasureTheory
open scoped NNReal

def shiftedMoment {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (X : Ξ → ℝ)
    (p t : ℝ) := ∫ b, |X b + t| ^ p ∂ν

def poissonSide {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (X : Ξ → ℝ)
    (p c : ℝ) (r : ℝ≥0) :=
  ∑' j : ℕ, poissonPMFReal r j * shiftedMoment ν X p (c * ((j:ℝ) - r))

/-- The upper bound implied by Pinelis's suggested extension of (16), with
q = p. The positive budgets are parametrized by A = r c^p and B = r c².
Disproving this bound also disproves the equality of the supremum with the
same right-hand side, for either exact budgets or budgets bounded above. -/
def ProposedUpperBound : Prop :=
  ∀ (p c : ℝ) (r : ℝ≥0), 4 < p → p < 5 → 0 < c → 0 < r →
    ∀ {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (X : Ξ → ℝ), Measurable X → Integrable X ν → (∫ b, X b ∂ν) = 0 →
      Integrable (fun b => |X b| ^ p) ν →
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (Y : Fin n → Ω → ℝ), iIndepFun Y μ →
      (∀ i, Measurable (Y i)) → (∀ i, Integrable (Y i) μ) →
      (∀ i, Integrable (fun w => |Y i w|^p) μ) →
      (∀ i, Integrable (fun w => (Y i w)^2) μ) →
      (∀ i, (∫ w, Y i w ∂μ) = 0) →
      (∑ i, ∫ w, (Y i w)^2 ∂μ) = r * c^2 →
      (∑ i, ∫ w, |Y i w|^p ∂μ) = r * c^p →
      (∫ w, shiftedMoment ν X p (∑ i, Y i w) ∂μ) ≤
        max (poissonSide ν X p c r) (poissonSide ν X p (-c) r)


/-- The set under the exact-budget supremum in equation (16). The
probability space of the independent summands can vary with the family. -/
def attainableMoments {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (X : Ξ → ℝ)
    (p c : ℝ) (r : ℝ≥0) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (n : ℕ) (Y : Fin n → Ω → ℝ),
      iIndepFun Y μ ∧
      (∀ i, Measurable (Y i)) ∧ (∀ i, Integrable (Y i) μ) ∧
      (∀ i, Integrable (fun w => |Y i w|^p) μ) ∧
      (∀ i, Integrable (fun w => (Y i w)^2) μ) ∧
      (∀ i, (∫ w, Y i w ∂μ) = 0) ∧
      (∑ i, ∫ w, (Y i w)^2 ∂μ) = r * c^2 ∧
      (∑ i, ∫ w, |Y i w|^p ∂μ) = r * c^p ∧
      z = ∫ w, shiftedMoment ν X p (∑ i, Y i w) ∂μ}

/-- Pinelis (16), exact budgets and q = p, in the proposed range. The
least-upper-bound formulation avoids assigning a value to an unbounded
or empty supremum. -/
def ProposedSharpLaw : Prop :=
  ∀ (p c : ℝ) (r : ℝ≥0), 4 < p → p < 5 → 0 < c → 0 < r →
    ∀ {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (X : Ξ → ℝ), Measurable X → Integrable X ν → (∫ b, X b ∂ν) = 0 →
      Integrable (fun b => |X b| ^ p) ν →
      IsLUB (attainableMoments ν X p c r)
        (max (poissonSide ν X p c r) (poissonSide ν X p (-c) r))


/-! ### Integer certificates

At unit scale a shifted power is a fourth power times a square root,
divided by 32. The factor 64 in the comparison also accounts for the
fair coin. The integer calculations use kernel reduction.
-/

def scale : ℕ := 10^8

/-- Candidates for the lower endpoint of scale times √(2a).
Correctness never assumes that the table entries are accurate. -/
def guess (a : ℕ) : ℕ :=
  if a = 1 then 141421356 else
  if a = 3 then 244948974 else
  if a = 5 then 316227766 else
  if a = 7 then 374165738 else
  if a = 9 then 424264068 else
  if a = 11 then 469041575 else
  if a = 13 then 509901951 else
  if a = 15 then 547722557 else
  if a = 17 then 583095189 else
  if a = 19 then 616441400 else
  if a = 21 then 648074069 else
  if a = 23 then 678232998 else
  if a = 25 then 707106781 else
  if a = 27 then 734846922 else
  if a = 29 then 761577310 else
  if a = 31 then 787400787 else
  if a = 33 then 812403840 else
  if a = 35 then 836660026 else
  if a = 37 then 860232526 else
  if a = 39 then 883176086 else
  0

/-- Check each proposed bracket by squaring. On failure fall back to
the safe interval [0,x+1]. The error argument is 0 for a lower bound
and 1 for an upper bound. -/
def endpoint (error a : ℕ) : ℕ :=
  let x := 2*a*scale^2
  let g := guess a
  if g*g ≤ x ∧ x ≤ (g+1)*(g+1) then g+error else (x+1)*error

def weighted (error a : ℕ) := a^4 * endpoint error a

def shiftedCount (error u v : ℕ) :=
  weighted error (Nat.dist (5 + 2*u) (2*v)) +
  weighted error (Nat.dist (5 + 2*v) (2*u))

def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f n

/-- This quotient is convenient for computation. We rewrite it to
Nat.choose before using its counting interpretation. -/
def combinations (n j : ℕ) : ℕ := n.descFactorial j / j.factorial

def rareCount : ℕ := prefixSum (fun j => combinations 300 j * 598^(300-j) *
  prefixSum (fun i => combinations j i * shiftedCount 0 (2*i) j) (j+1)) 13

def poissonCount : ℕ := prefixSum (fun j =>
  (Nat.factorial 17 / j.factorial) * shiftedCount 1 j 1) 18

set_option maxHeartbeats 1400000 in
theorem rareArithmetic : 154936 * 600^300 * (64 * scale) < 1000 * rareCount := by
  decide +kernel

set_option maxHeartbeats 1400000 in
theorem poissonArithmetic :
    3678794412 * poissonCount * 10000 <
      1549319 * 10^10 * (64 * scale) * Nat.factorial 17 := by
  decide +kernel

section Approximation

lemma lower_root (a : ℕ) : (endpoint 0 a)^2 ≤ 2*a*scale^2 := by
  unfold endpoint
  dsimp only
  split
  · next h => simpa only [add_zero, sq] using h.1
  · simp

lemma upper_root (a : ℕ) : 2*a*scale^2 ≤ (endpoint 1 a)^2 := by
  unfold endpoint
  dsimp only
  split
  · next h => simpa only [sq] using h.2
  · rw [mul_one]
    exact le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide : 2 ≠ 0) _)

lemma lower_sqrt (a : ℕ) :
    (endpoint 0 a : ℝ) ≤ Real.sqrt ((2*a*scale^2 : ℕ) : ℝ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast lower_root a

lemma upper_sqrt (a : ℕ) :
    Real.sqrt ((2*a*scale^2 : ℕ) : ℝ) ≤ (endpoint 1 a : ℝ) := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity, by exact_mod_cast upper_root a⟩

lemma scale_power (a : ℕ) :
    (32*scale : ℝ) * ((a : ℝ)/2)^((9:ℝ)/2) =
      (a : ℝ)^4 * Real.sqrt ((2*a*scale^2 : ℕ) : ℝ) := by
  have h : Real.sqrt ((2*a*scale^2 : ℕ) : ℝ) = Real.sqrt ((a : ℝ)/2) * (2*scale) := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2*scale), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h, Real.rpow_div_two_eq_sqrt _ (by positivity)]
  rw [show (9:ℝ) = (↑(9:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (9:ℕ) = 2*4+1 by decide, pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
  ring

lemma lower_power (a : ℕ) :
    (weighted 0 a : ℝ) ≤ (32*scale : ℝ) * ((a : ℝ)/2)^((9:ℝ)/2) := by
  rw [weighted, Nat.cast_mul, Nat.cast_pow, scale_power]
  exact mul_le_mul_of_nonneg_left (lower_sqrt a) (by positivity)

lemma upper_power (a : ℕ) :
    (32*scale : ℝ) * ((a : ℝ)/2)^((9:ℝ)/2) ≤ (weighted 1 a : ℝ) := by
  rw [weighted, Nat.cast_mul, Nat.cast_pow, scale_power]
  exact mul_le_mul_of_nonneg_left (upper_sqrt a) (by positivity)

lemma cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ) - b| := by
  unfold Nat.dist
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def shifted (x : ℝ) := (|5/2+x|^((9:ℝ)/2) + |5/2-x|^((9:ℝ)/2)) / 2

lemma shifted_dist (u v : ℕ) :
    64*(scale:ℝ) * shifted (u-v) =
      32*(scale:ℝ) * ((Nat.dist (5+2*u) (2*v) : ℝ)/2)^((9:ℝ)/2) +
      32*(scale:ℝ) * ((Nat.dist (5+2*v) (2*u) : ℝ)/2)^((9:ℝ)/2) := by
  rw [shifted, cast_dist, cast_dist]
  push_cast
  rw [show (5+2*(u:ℝ)-2*v) = 2*(5/2+(u-v)) by ring,
      show (5+2*(v:ℝ)-2*u) = 2*(5/2-(u-v)) by ring, abs_mul, abs_mul, abs_of_pos
        (by norm_num : (0:ℝ)<2)]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel_left₀ _
        (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma lower_shifted (u v : ℕ) : (shiftedCount 0 u v : ℝ) ≤ 64*scale * shifted (u-v) := by
  rw [shifted_dist, shiftedCount, Nat.cast_add]
  exact add_le_add (lower_power _) (lower_power _)

lemma upper_shifted (u v : ℕ) : 64*scale * shifted (u-v) ≤ (shiftedCount 1 u v : ℝ) := by
  rw [shifted_dist, shiftedCount, Nat.cast_add]
  exact add_le_add (upper_power _) (upper_power _)

lemma cast_prefixSum (f : ℕ → ℕ) (k : ℕ) :
    (prefixSum f k : ℝ) = ∑ i ∈ range k, (f i : ℝ) := by
  induction k with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum, Nat.cast_add, sum_range_succ, ih]

end Approximation

/-- In an alphabet of size 600, 598 symbols give zero, one gives +1 and
one gives −1. Count words of length 300 by their number j of nonzero
letters and by the number i of positive letters among those. -/
def rareRow (j : ℕ) : ℝ :=
  (Nat.choose 300 j : ℝ) * 598^(300-j) *
    ∑ i ∈ range (j+1), (j.choose i : ℝ) * shifted (2*(i:ℝ) - j)

def rareMoment : ℝ := (∑ j ∈ range 301, rareRow j) / 600^300

lemma rare_nonneg (j : ℕ) : 0 ≤ rareRow j := by
  unfold rareRow shifted
  positivity

lemma rare_lower :
    (rareCount : ℝ) ≤ 64*scale * ∑ j ∈ range 301, rareRow j := by
  have cut : ∑ j ∈ range 13, rareRow j ≤ ∑ j ∈ range 301, rareRow j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by decide)) (fun j _ _ => rare_nonneg j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cut (by positivity))
  rw [rareCount, cast_prefixSum, mul_sum]
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_prefixSum, rareRow]
  rw [combinations, ← Nat.choose_eq_descFactorial_div_factorial, mul_left_comm (64 * (scale:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_mul, combinations, ← Nat.choose_eq_descFactorial_div_factorial,
      mul_left_comm (64 * (scale:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using lower_shifted (2*i) j

theorem rare_strict : 154.936 < rareMoment := by
  have h : (154936:ℝ) * 600^300 * (64*scale) < 1000 * rareCount := by
    exact_mod_cast rareArithmetic
  have hscale : (0:ℝ) < 64*scale := by unfold scale; positivity
  rw [rareMoment, lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hscale.le
  linarith only [h, rare_lower]

/-! ### The full Poisson series

Keep the first eighteen terms, bound exp(−1) from above, and dominate
the remaining tail by a geometric progression. -/

def seriesTerm (j : ℕ) : ℝ := shifted ((j:ℝ)-1) / (j.factorial : ℝ)

def poissonMoment : ℝ :=
  ∑' j : ℕ, poissonPMFReal 1 j * shifted ((j:ℝ)-1)

lemma series_nonneg (j : ℕ) : 0 ≤ seriesTerm j := by
  unfold seriesTerm shifted
  positivity

lemma poisson_partial :
    (64*(scale:ℝ)*Nat.factorial 17) * ∑ j ∈ range 18, seriesTerm j ≤ poissonCount := by
  rw [poissonCount, cast_prefixSum, mul_sum]
  apply sum_le_sum
  intro j hj
  have h17 : j ≤ 17 := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  have hfac : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [seriesTerm, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial h17) hfac.ne']
  have scaled := mul_le_mul_of_nonneg_left (upper_shifted j 1)
      (by positivity : (0:ℝ) ≤ (Nat.factorial 17 : ℝ)/j.factorial)
  rw [Nat.cast_one] at scaled
  apply le_trans _ scaled
  apply le_of_eq
  ring

lemma poisson_partial_bound :
    Real.exp (-1) * ∑ j ∈ range 18, seriesTerm j < 154.9319 := by
  have h : (3678794412:ℝ) * poissonCount * 10000 <
      1549319 * 10^10 * (64 * scale) * Nat.factorial 17 := by
    exact_mod_cast poissonArithmetic
  have hscale : (0:ℝ) < 64*scale*Nat.factorial 17 := by
    unfold scale
    positivity
  have nn : 0 ≤ ∑ j ∈ range 18, seriesTerm j := sum_nonneg (fun j _ => series_nonneg j)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right Real.exp_neg_one_lt_d9.le nn)
  apply lt_of_mul_lt_mul_right _ hscale.le
  have hc := poisson_partial
  rw [mul_assoc, mul_comm (∑ j ∈ range 18, seriesTerm j)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 0.3678794412))
  norm_num at h ⊢
  linarith only [h]

private def major (j : ℕ) : ℝ := ((j:ℝ)+3)^5 / (j.factorial : ℝ)

private lemma term_major (j : ℕ) (h : 1 ≤ j) : seriesTerm j ≤ major j := by
  have hj : (1:ℝ) ≤ j := by exact_mod_cast h
  have single (x : ℝ) (hx : |x| ≤ (j:ℝ)+3) : |x|^((9:ℝ)/2) ≤ ((j:ℝ)+3)^5 := by
    calc
      _ ≤ ((j:ℝ)+3)^((9:ℝ)/2) := Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)
      _ ≤ ((j:ℝ)+3)^(↑(5:ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_natCast _ _
  have h₁ := single (5/2 + ((j:ℝ)-1)) (by rw [abs_le]; constructor <;> linarith)
  have h₂ := single (5/2 - ((j:ℝ)-1)) (by rw [abs_le]; constructor <;> linarith)
  unfold seriesTerm major shifted
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

private lemma major_step (j : ℕ) (hj : 18 ≤ j) : major (j+1) ≤ major j * (1/2) := by
  have hj' : (18:ℝ) ≤ j := by exact_mod_cast hj
  have hfac : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hr : ((j:ℝ)+1+3)^5 ≤ (3/2*((j:ℝ)+3))^5 := by gcongr; linarith
  rw [mul_pow] at hr
  have ha := mul_le_mul_of_nonneg_right hj' (by positivity : (0:ℝ) ≤ ((j:ℝ)+3)^5)
  unfold major
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hfac]
  rw [← mul_assoc _ ((j:ℝ)+1) (j.factorial:ℝ)]
  apply mul_le_mul_of_nonneg_right _ hfac.le
  linarith only [ha, hr, show (0:ℝ) ≤ ((j:ℝ)+3)^5 by positivity]

private lemma major_geometric (n : ℕ) :
    major (n+18) ≤ (1/10^8:ℝ) * (1/2)^n := by
  induction n with
  | zero => norm_num [major, Nat.factorial]
  | succ n ih =>
    rw [Nat.succ_add, pow_succ _ n, ← mul_assoc]
    exact (major_step (n+18) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem poisson_series :
    Summable seriesTerm ∧ ∑' n, seriesTerm (n+18) ≤ (2/10^8 : ℝ) := by
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have summ := geo.mul_left (1/10^8:ℝ)
  have upper (n : ℕ) := (term_major (n+18) (by omega)).trans (major_geometric n)
  have tail := Summable.of_nonneg_of_le (fun n => series_nonneg (n+18)) upper summ
  refine ⟨(summable_nat_add_iff 18).mp tail, ?_⟩
  apply (tail.tsum_le_tsum upper summ).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem poisson_strict : poissonMoment < 154.932 := by
  have form : poissonMoment = Real.exp (-1) * ∑' j, seriesTerm j := by
    unfold poissonMoment
    rw [← tsum_mul_left]
    congr 1
    funext j
    simp [poissonPMFReal, seriesTerm]
    ring
  rw [form, ← poisson_series.1.sum_add_tsum_nat_add 18, mul_add]
  have tail := mul_le_mul_of_nonneg_left poisson_series.2 (Real.exp_pos (-1)).le
  linarith only [tail, poisson_partial_bound, Real.exp_neg_one_lt_d9]

theorem rare_exceeds_poisson : poissonMoment < rareMoment :=
  lt_trans poisson_strict (lt_trans (by norm_num : (154.932 : ℝ) < 154.936) rare_strict)

/-! ### The experiment on uniform words -/

/-- One positive letter, one negative letter and 598 zeros. -/
def trial : Fin 600 → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (Fin.cons (α := fun _ => ℝ) (-1) (fun _ => 0))

def wordSum {n : ℕ} (w : Fin n → Fin 600) : ℝ := ∑ i, trial (w i)

theorem single_trial (f : ℝ → ℝ) :
    (∑ a, f (trial a)) = f 1 + f (-1) + 598 * f 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [trial, add_assoc]

theorem budgets :
    (∑ a, trial a) = 0 ∧ 300 * (∑ a, (trial a)^2) = (600:ℝ) ∧
      300 * (∑ a, |trial a|^((9:ℝ)/2)) = (600:ℝ) := by
  have mean := single_trial id
  have second := single_trial (fun x => x^2)
  have order := single_trial (fun x => |x|^((9:ℝ)/2))
  simp only [id_eq] at mean
  rw [mean, second, order]
  norm_num [Real.zero_rpow (show (9:ℝ)/2 ≠ 0 by norm_num)]

/-- Two binomial expansions suffice. First choose the nonzero
letters, then their signs. Translations commute, so these expansions
can be made before evaluating the test function. -/
abbrev Operator := Module.End ℝ (ℝ → ℝ)

def translate (t : ℝ) : Operator where
  toFun f x := f (x+t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bothSigns : Operator := translate 1 + translate (-1)

def allLetters : Operator := bothSigns + (598:ℝ) • (1:Operator)

theorem letter_sum (f : ℝ → ℝ) (x : ℝ) :
    (∑ i, f (x + trial i)) = allLetters f x := by
  rw [single_trial (fun t => f (x+t))]
  simp [allLetters, bothSigns, translate]

/-- A word can be read by removing its first letter. -/
theorem sum_words (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (∑ w : Fin n → Fin 600, f (x + wordSum w)) = (allLetters^n) f x := by
  induction n generalizing x with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← letter_sum]
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin 600)
    rw [← Equiv.sum_comp e (fun w => f (x + wordSum w)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [← ih]
    apply sum_congr rfl
    intro w _
    rw [wordSum, Fin.sum_univ_succ]
    simp [e, wordSum, add_assoc]

theorem translated (t : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (translate t ^ m) f x = f (x + m*t) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (translate t ^ m) f (x+t) = _
    rw [ih, Nat.cast_succ]
    congr 1
    ring

theorem signs_commute : Commute (translate 1) (translate (-1)) := by
  show translate 1 * translate (-1) = translate (-1) * translate 1
  ext f x
  change f (x+1+ -1) = f (x+ -1 + 1)
  ring_nf

theorem count_signs (j : ℕ) (f : ℝ → ℝ) :
    (bothSigns^j) f 0 =
      ∑ i ∈ range (j+1), (j.choose i : ℝ) * f (2*(i:ℝ)-j) := by
  rw [bothSigns, signs_commute.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Module.End.mul_apply, Module.End.mul_apply, translated, translated,
    Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_sub hij]
  congr 2
  ring

theorem count_by_nonzero_letters (n : ℕ) (f : ℝ → ℝ) :
    (allLetters^n) f 0 =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * 598^(n-j) *
        ∑ i ∈ range (j+1), (j.choose i : ℝ) * f (2*(i:ℝ)-j) := by
  have hc := (Commute.one_right bothSigns).smul_right (598:ℝ)
  rw [allLetters, hc.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
    smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, map_smul, map_nsmul,
    Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, count_signs]
  ring

theorem expectation_on_words :
    (∑ w : Fin 300 → Fin 600, shifted (wordSum w)) / (600:ℝ)^300 = rareMoment := by
  have h := sum_words 300 shifted 0
  simp only [zero_add] at h
  rw [h, count_by_nonzero_letters]
  rfl

/-- The law of a single uniform letter. -/
def uniformLaw (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  (PMF.uniformOfFintype α).toMeasure

instance uniformProbability (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (uniformLaw α) := by
  unfold uniformLaw
  infer_instance

theorem uniformAverage {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ a, f a ∂uniformLaw α) = (∑ a, f a) / Fintype.card α := by
  rw [integral_fintype f .of_finite, sum_div]
  apply sum_congr rfl
  intro a _
  simp [Measure.real, uniformLaw, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a),
    div_eq_mul_inv, mul_comm]

def coin : Bool → ℝ := fun b => if b then 5/2 else -(5/2)

theorem centred_coin : (∫ b, coin b ∂uniformLaw Bool) = 0 := by
  rw [uniformAverage, Fintype.sum_bool]
  simp [coin]

theorem fair_shift (t : ℝ) :
    shiftedMoment (uniformLaw Bool) coin (9/2) t = shifted t := by
  rw [shiftedMoment, uniformAverage, Fintype.sum_bool]
  simp only [coin, if_true, Bool.false_eq_true, if_false, Fintype.card_bool, Nat.cast_ofNat]
  rw [show -(5/2:ℝ) + t = -(5/2-t) by ring, abs_neg]
  rfl

theorem fair_poisson (c : ℝ) (hc : c = 1 ∨ c = -1) :
    poissonSide (uniformLaw Bool) coin (9/2) c 1 = poissonMoment := by
  apply tsum_congr
  intro j
  rw [fair_shift, NNReal.coe_one]
  rcases hc with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, shifted, shifted, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

abbrev Word (n : ℕ) := Fin n → Fin 600

def independentLetters (n : ℕ) : Measure (Word n) :=
  Measure.pi (fun _ : Fin n => uniformLaw (Fin 600))

instance wordProbability (n : ℕ) : IsProbabilityMeasure (independentLetters n) := by
  unfold independentLetters
  infer_instance

def summand {n : ℕ} (i : Fin n) (w : Word n) := trial (w i)

theorem independent_summands (n : ℕ) :
    iIndepFun (fun i : Fin n => summand i) (independentLetters n) :=
  iIndepFun_pi (μ := fun _ : Fin n => uniformLaw (Fin 600)) (X := fun _ => trial)
    (fun _ => (measurable_of_finite _).aemeasurable)

theorem letter_expectation {n : ℕ} (i : Fin n) (f : ℝ → ℝ) :
    (∫ w, f (summand i w) ∂independentLetters n) = (∑ a, f (trial a)) / 600 := by
  have preservation := measurePreserving_eval (fun _ : Fin n => uniformLaw (Fin 600)) i
  have h := integral_map (μ := Measure.pi (fun _ : Fin n => uniformLaw (Fin 600)))
    preservation.measurable.aemeasurable
    (measurable_of_finite (fun a => f (trial a))).aestronglyMeasurable
  rw [preservation.map_eq, uniformAverage, Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.symm

theorem word_expectation (n : ℕ) (f : Word n → ℝ) :
    (∫ w, f w ∂independentLetters n) = (∑ w, f w) / 600^n := by
  rw [integral_fintype f .of_finite, sum_div]
  apply sum_congr rfl
  intro w _
  rw [Measure.real, independentLetters, ← Set.univ_pi_singleton w, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp [uniformLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    div_eq_mul_inv, mul_comm]

theorem proposed_upper_bound_false : ¬ ProposedUpperBound := by
  intro claimed
  obtain ⟨hm,h₂,hp⟩ := budgets
  have h := claimed (9/2) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uniformLaw Bool) coin (measurable_of_finite _) .of_finite centred_coin .of_finite
    (independentLetters 300) 300 summand (independent_summands _)
    (fun _ => measurable_of_finite _) (fun _ => .of_finite)
    (fun _ => .of_finite) (fun _ => .of_finite)
  have hmean (i : Fin 300) : (∫ w, summand i w ∂independentLetters 300) = 0 := by
    have h' := letter_expectation i id
    simp only [id_eq, hm, zero_div] at h'
    exact h'
  specialize h hmean
  have h₂' (i : Fin 300) := letter_expectation i (fun x => x^2)
  have hp' (i : Fin 300) := letter_expectation i (fun x => |x|^((9:ℝ)/2))
  simp only [h₂', hp', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    NNReal.coe_one, one_pow, Real.one_rpow, mul_one] at h
  specialize h (by linarith only [h₂]) (by linarith only [hp])
  rw [fair_poisson 1 (Or.inl rfl), fair_poisson (-1) (Or.inr rfl), max_self, word_expectation] at h
  simp only [fair_shift] at h
  apply rare_exceeds_poisson.not_ge
  rw [← expectation_on_words]
  exact h

/-- Neither sign involves an undefined expectation in this example. -/
theorem poisson_sides_summable (c : ℝ) (hc : c = 1 ∨ c = -1) :
    Summable (fun j : ℕ => poissonPMFReal 1 j *
      shiftedMoment (uniformLaw Bool) coin (9/2) (c * ((j:ℝ)-1))) := by
  refine (poisson_series.1.mul_left (Real.exp (-1))).congr ?_
  intro j
  have hs : shifted (c * ((j:ℝ)-1)) = shifted ((j:ℝ)-1) := by
    rcases hc with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, shifted, shifted, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  rw [fair_shift, hs]
  simp [seriesTerm, poissonPMFReal]
  ring

theorem proposed_sharp_law_false : ¬ ProposedSharpLaw := by
  intro claimed
  apply proposed_upper_bound_false
  intro p c r hlo hhi hc hr Ξ mΞ ν hν X mx ix zx px Ω mΩ μ hμ n Y ind my iy py sy zy b a
  exact (claimed p c r hlo hhi hc hr ν X mx ix zx px).1
    ⟨Ω, mΩ, μ, hμ, n, Y, ind, my, iy, py, sy, zy, b, a, rfl⟩

/-! ### Symmetric shifts below the fourth moment

The compound Poisson comparison uses only the following estimate at a
single frequency. The weight w is the real characteristic function of
the shift. It is allowed to be negative.
-/

namespace Symmetric

theorem disk_comparison {a b g w : ℝ} (ha : 0 ≤ a) (hg : a ≤ g)
    (hdisk : a^2 + b^2 ≤ g^2) (hw : |w| ≤ 1) :
    |w * (exp (-a) * cos b - exp (-g))| ≤ g - a := by
  have ea := exp_pos (-a)
  have small : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have balance : exp (-a) * exp a = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have decay : exp (-a) - exp (-g) ≤ g - a := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-g)) ea.le
    rw [← exp_add, show -a+(a-g) = -g by ring] at h
    nlinarith [mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hg)]
  have rotation : exp (-a) * (1 - cos b) ≤ g - a := by
    by_cases h : g - a ≤ 2
    · have hb : 1 - cos b ≤ exp a * (g - a) := by
        calc
          _ ≤ b^2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := b)]
          _ ≤ (a+(g-a)/2) * (g-a) := by nlinarith
          _ ≤ exp a * (g-a) := mul_le_mul_of_nonneg_right
            (by linarith [add_one_le_exp a]) (sub_nonneg.mpr hg)
      have ht := mul_le_mul_of_nonneg_left hb ea.le
      rwa [← mul_assoc, balance, one_mul] at ht
    · have h' := mul_le_mul_of_nonneg_left (neg_one_le_cos b) ea.le
      linarith
  have normdiff : |exp (-a) * cos b - exp (-g)| ≤ g - a := by
    have order : exp (-g) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
    have le := mul_le_mul_of_nonneg_left (cos_le_one b) ea.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans normdiff

/-- Squaring the Taylor error for the complex exponential makes its
derivative factor as x times the elementary cosine bound. -/
private def slack (x : ℝ) := x^4 / 4 - (1-cos x)^2 - (x-sin x)^2

private lemma slack_nonneg_right {x : ℝ} (hx : 0 ≤ x) : 0 ≤ slack x := by
  have deriv (u : ℝ) : HasDerivAt slack (u*(u^2-2+2*cos u)) u := by
    unfold slack
    convert ((((hasDerivAt_id' u).pow 4).div_const 4).sub
      (((hasDerivAt_const u 1).sub (hasDerivAt_cos u)).pow 2)).sub
      (((hasDerivAt_id' u).sub (hasDerivAt_sin u)).pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  have mono : MonotoneOn slack (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (deriv u).hasDerivWithinAt) ?_
    intro u hu
    have h : 0 ≤ u := interior_subset hu
    exact mul_nonneg h (by linarith [one_sub_sq_div_two_le_cos (x := u)])
  have h := mono (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx
  simpa [slack] using h

def compensated (u : ℝ) : ℂ := ⟨cos u-1, sin u-u⟩

theorem taylor_disk (u : ℝ) : ‖compensated u‖ ≤ u^2 / 2 := by
  have hs : 0 ≤ slack u := by
    rcases le_total 0 u with h | h
    · exact slack_nonneg_right h
    · have h' := slack_nonneg_right (neg_nonneg.mpr h)
      rw [show slack (-u) = slack u by unfold slack; rw [cos_neg, sin_neg]; ring] at h'
      exact h'
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Complex.normSq_apply]
  simp only [compensated]
  unfold slack at hs
  nlinarith

/-- The exact integrand comparison for any Lévy measure with finite
second moment, including arbitrary signed real characteristic weights. -/
theorem symmetric_integrand (G : Measure ℝ) (hG : Integrable (fun x => x^2) G)
    (t w : ℝ) (hw : |w| ≤ 1) :
    let z := ∫ x, compensated (t*x) ∂G
    let g := t^2 / 2 * ∫ x, x^2 ∂G
    |w * (exp z.re * cos z.im - exp (-g))| ≤ g + z.re := by
  intro z g
  have bound (x : ℝ) : ‖compensated (t*x)‖ ≤ t^2 / 2 * x^2 :=
    (taylor_disk _).trans_eq (by ring)
  have integrable : Integrable (fun x => compensated (t*x)) G := by
    apply (hG.const_mul (t^2/2)).mono' _ (ae_of_all G bound)
    have hc : Continuous (fun x => compensated (t*x)) := by
      have form (x : ℝ) : compensated (t*x) =
          ((cos (t*x)-1 : ℝ) : ℂ) + ((sin (t*x)-t*x : ℝ) : ℂ) * Complex.I := by
        exact (Complex.re_add_im (compensated (t*x))).symm
      simp_rw [form]
      fun_prop
    exact hc.aestronglyMeasurable
  have hz : ‖z‖ ≤ g := by
    dsimp only [z, g]
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hG.const_mul (t^2/2)) (ae_of_all G bound)
  have nonpos : z.re ≤ 0 := by
    change RCLike.re (∫ x, compensated (t*x) ∂G) ≤ 0
    rw [← integral_re integrable]
    apply integral_nonpos
    intro x
    exact sub_nonpos.mpr (cos_le_one _)
  have ag : -z.re ≤ g := (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans hz)
  have hs := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  have h := disk_comparison (a := -z.re) (b := z.im) (neg_nonneg.mpr nonpos) ag
    (by nlinarith) hw
  simpa only [neg_neg, sub_neg_eq_add] using h

end Symmetric

end
end Moments23
