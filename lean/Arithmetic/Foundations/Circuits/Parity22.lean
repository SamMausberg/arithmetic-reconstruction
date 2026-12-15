import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-!
# The integer calculation in sparse approximation of symmetric functions

The coefficient table of the quotient is read along indices divisible by the
prime. For the remainder only the first digit is needed. The decoding theorem
uses just one coefficient per digit of the final quotient.
-/

namespace Parity22
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem quotient (U s : ℕ) :
    Nat.choose U (p * s) ≡ Nat.choose (U / p) s [MOD p] := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  simpa [Nat.mul_div_cancel_left _ hp] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := U) (k := p * s) (p := p))

theorem remainder (U : ℕ) {s : ℕ} (hs : s < p) :
    Nat.choose U s ≡ Nat.choose (U % p) s [MOD p] := by
  simpa [Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := U) (k := s) (p := p))

/-- The coefficient at a power of the characteristic reads the corresponding digit. -/
theorem digit (U i : ℕ) :
    Nat.choose U (p ^ i) ≡ U / p ^ i [MOD p] := by
  induction i generalizing U with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact (quotient U (p ^ i)).trans (ih (U / p))

theorem same_residue (U V a : ℕ)
    (h : ∀ i < a, Nat.choose U (p ^ i) ≡ Nat.choose V (p ^ i) [MOD p]) :
    U ≡ V [MOD p ^ a] := by
  induction a generalizing U V with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ a ih =>
    have units : U % p = V % p := by simpa [Nat.ModEq] using h 0 (by omega)
    have higher : U / p ≡ V / p [MOD p ^ a] := by
      apply ih
      intro i hi
      have hh := h (i+1) (by omega)
      rw [pow_succ'] at hh
      exact ((quotient U (p ^ i)).symm.trans hh).trans (quotient V (p ^ i))
    rw [pow_succ']
    have joined := (higher.mul_left' p).add_left (U % p)
    rw [Nat.mod_add_div, units, Nat.mod_add_div] at joined
    exact joined

/-- At level i, B i is the sum of the surviving quotients and R i the
sum of the discarded digits. No carry convention is imposed on R i. -/
theorem telescope (p j : ℕ) (B R : ℕ → ℕ)
    (step : ∀ i < j, B i = p * B (i+1) + R i) :
    B 0 = p ^ j * B j + ∑ i ∈ range j, p ^ i * R i := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (ih (fun i hi => step i (by omega))).trans ?_
    rw [step j (by omega), sum_range_succ, pow_succ]
    ring

/-- The exact list of remainders and the low digits of the root
determine at most one integer close to the sample estimate. -/
theorem decode (j a A sample guess : ℕ) (B R : ℕ → ℕ)
    (step : ∀ i < j, B i = p * B (i+1) + R i)
    (width : 2*A < p ^ j * p ^ a)
    (located : B 0 ≤ sample + A ∧ sample ≤ B 0 + A)
    (accepted :
      p ^ j * guess + (∑ i ∈ range j, p ^ i * R i) ≤ sample + A ∧
      sample ≤ p ^ j * guess + (∑ i ∈ range j, p ^ i * R i) + A)
    (digits : ∀ i < a, Nat.choose (B j) (p ^ i) ≡ Nat.choose guess (p ^ i) [MOD p]) :
    B 0 = p ^ j * guess + ∑ i ∈ range j, p ^ i * R i := by
  have h := ((same_residue (B j) guess a digits).mul_left' (p ^ j)).add_right
      (∑ i ∈ range j, p ^ i * R i)
  rw [← telescope p j B R step] at h
  exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

end Parity22
