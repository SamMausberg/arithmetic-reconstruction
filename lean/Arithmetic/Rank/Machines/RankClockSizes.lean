import Arithmetic.Rank.Machines.RankClockArithmetic
/-!
Integral sizes for finite prefixes. The clock levels are halved at each
step. Each reader level uses two copies of its successor or an emission.
-/
namespace RankClock
open Finset

def total (k : ℕ) := 4^k

def width (k j : ℕ) := if j < k then 2 * 4^(k-(j+1)) * 2^j else 0

def readWidth (k j : ℕ) :=
  ∑ t ∈ range k, if j ≤ t then emit t * 4^(k-(t+1)) * 2^j else 0

theorem width_vanish {k j : ℕ} (h : k ≤ j) : width k j = 0 := by
  simp [width,Nat.not_lt.mpr h]

theorem read_vanish {k j : ℕ} (h : k ≤ j) : readWidth k j = 0 := by
  unfold readWidth
  refine sum_eq_zero ?_
  intro t ht
  have ht' := mem_range.mp ht
  rw [if_neg (by omega)]

theorem start_size (k : ℕ) : 2 * width k 0 ≤ total k := by
  cases k with
  | zero => simp [width,total]
  | succ k =>
    simp only [width,total,Nat.succ_pos,if_true,zero_add,Nat.add_sub_cancel,
      pow_zero,mul_one,pow_succ]
    omega

theorem width_step (k j : ℕ) : 2*width k (j+1) ≤ width k j := by
  by_cases h : j + 1 < k
  · unfold width
    rw [if_pos h, if_pos (by omega),show k-(j+1) = (k-(j+1+1))+1 by omega,
      pow_succ,pow_succ]
    exact le_of_eq (by ring)
  · rw [width_vanish (by omega : k ≤ j+1),mul_zero]
    exact Nat.zero_le _

theorem read_step (k j : ℕ) :
    2*readWidth k j = emit j * width k j + readWidth k (j+1) := by
  have h₀ : emit j * width k j =
      ∑ t ∈ range k, if j = t then 2*(emit t * 4^(k-(t+1)) * 2^j) else 0 := by
    simp only [sum_ite_eq,mem_range]
    unfold width
    split <;> ring
  rw [h₀, readWidth,readWidth,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rcases lt_trichotomy j t with h|h|h
  · rw [if_pos h.le,if_neg h.ne,if_pos (show j+1 ≤ t from h), pow_succ]
    ring
  · subst t
    simp
  · simp [not_le.mpr h,h.ne',show ¬j+1≤t by omega]

theorem read_le_width (k j : ℕ) : readWidth k j ≤ width k j := by
  by_cases hj : j ≤ k
  · refine Nat.decreasingInduction (n := k)
      (motive := fun i _ => readWidth k i ≤ width k i) ?_ ?_ hj
    · intro i _ hi
      have h₁ := read_step k i
      have h₂ := width_step k i
      have h₃ := Nat.mul_le_mul_right (width k i) (emit_le i)
      omega
    · simp [read_vanish le_rfl,width_vanish le_rfl]
  · rw [read_vanish (by omega : k ≤ j)]
    exact Nat.zero_le _

theorem sum_width (k : ℕ) : ∑ j ∈ range k, width k j ≤ total k := by
  have h (m : ℕ) : (∑ j ∈ range m, width k j) + 2*width k m ≤ 2*width k 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have := width_step k m
      omega
  have hs := h k
  have ht := start_size k
  omega

theorem sum_read (k : ℕ) : ∑ j ∈ range k, readWidth k j ≤ total k := by
  apply le_trans _ (sum_width k)
  exact sum_le_sum (fun i _ => read_le_width k i)

theorem read_zero (k : ℕ) : (readWidth k 0:ℝ) = total k * reward k := by
  unfold readWidth total reward
  rw [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [if_pos (Nat.zero_le t),pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h := mem_range.mp ht
  rw [← mul_div_assoc, eq_div_iff (by positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel h,mul_comm]

end RankClock
