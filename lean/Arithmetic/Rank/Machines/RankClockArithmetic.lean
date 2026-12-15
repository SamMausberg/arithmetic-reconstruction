import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite update rule whose discounted emission count is a Liouville number
up to a rational shift. The current time j is the first clock. The two
additional coordinates are a countdown and the event index. Events occur
at j = k! - 1 for k ≥ 1.
-/

namespace RankClock
open LiouvilleNumber
noncomputable section

def tick : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
    let p := tick j
    if p.1 = 0 then ((j+1)*p.2 - 1,p.2+1) else (p.1-1,p.2)

def emit (j : ℕ) : ℕ := if (tick j).1 = 0 then 1 else 0

def reward (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (emit j : ℝ) / 4^(j+1)

def γ : ℝ := liouvilleNumber 4 - 1/4

theorem emit_le (j : ℕ) : emit j ≤ 1 := by
  unfold emit
  split <;> simp

theorem positive_index (j : ℕ) : 0 < (tick j).2 := by
  induction j with
  | zero => simp [tick]
  | succ j ih =>
    rw [tick]
    split <;> simp [ih]

theorem next_count {K : Type*} [Field K] (j : ℕ) :
    ((tick (j+1)).1 : K) = ((tick j).1:K) - 1 +
      ((j:K)+1) * ((tick j).2:K) * (emit j:K) := by
  have hp := positive_index j
  by_cases h : (tick j).1 = 0
  · have ht : 1 ≤ (j+1)*(tick j).2 := Nat.mul_pos (Nat.succ_pos _) hp
    simp only [tick, h, if_true, emit, Nat.cast_zero, Nat.cast_one]
    rw [Nat.cast_sub ht, Nat.cast_mul, Nat.cast_add]
    simp
    ring
  · have ht : 1 ≤ (tick j).1 := Nat.pos_of_ne_zero h
    simp [tick, emit,h,Nat.cast_sub ht]

theorem next_index {K : Type*} [Field K] (j : ℕ) :
    ((tick (j+1)).2 : K) = ((tick j).2:K) + (emit j:K) := by
  by_cases h : (tick j).1 = 0 <;> simp [tick,emit,h]

theorem reward_zero : reward 0 = 0 := by simp [reward]

theorem reward_step (j : ℕ) : reward (j+1) = reward j + (emit j:ℝ) / 4^(j+1) :=
  Finset.sum_range_succ _ _

theorem reward_mono : Monotone reward := by
  apply monotone_nat_of_le_succ
  intro j
  rw [reward_step]
  exact le_add_of_nonneg_right (by positivity)

theorem advance {j d b : ℕ} (h : tick j = (d,b)) (t : ℕ) (ht : t ≤ d) :
    tick (j+t) = (d-t,b) ∧ reward (j+t) = reward j := by
  induction t with
  | zero => simp [h]
  | succ t ih =>
    obtain ⟨hs,hr⟩ := ih (by omega)
    have hn : d-t ≠ 0 := by omega
    rw [← Nat.add_assoc, reward_step, tick]
    simp [hs,hn,hr,emit,Nat.sub_sub]

def atTime (m : ℕ) := m.factorial - 1

theorem at_time (m : ℕ) (hm : 1 ≤ m) :
    tick (atTime m) = (0,m) ∧
      reward (atTime m) + 1/4 = partialSum 4 (m-1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    change tick 0 = (0,1) ∧ reward 0 + 1/4 = partialSum 4 0
    simp [tick,reward_zero,partialSum]
  | succ m hm ih =>
    obtain ⟨hs,hr⟩ := ih
    have hp := Nat.factorial_pos m
    have hj : atTime m + 1 = m.factorial := Nat.sub_add_cancel hp
    have hh : tick m.factorial = (m.factorial * m - 1,m+1) := by
      rw [← hj,tick]
      simp [hs]
    have hfirst : reward m.factorial + 1/4 = partialSum 4 m := by
      conv_lhs => rw [← hj,reward_step]
      have he : emit (atTime m) = 1 := by simp [emit,hs]
      rw [he,hj,Nat.cast_one]
      have hp' := partialSum_succ 4 (m-1)
      rw [Nat.sub_add_cancel hm] at hp'
      linarith only [hp',hr]
    have hnext : atTime (m+1) = m.factorial + (m.factorial*m - 1) := by
      have hmp := Nat.mul_pos hp hm
      unfold atTime
      rw [Nat.factorial_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm m]
      omega
    rw [hnext]
    obtain ⟨h₁,h₂⟩ := advance hh _ le_rfl
    rw [h₁,h₂,Nat.sub_self]
    exact ⟨rfl,hfirst⟩

theorem reward_factorial (m : ℕ) (hm : 1 ≤ m) :
    reward m.factorial + 1/4 = partialSum 4 m := by
  obtain ⟨hs,hr⟩ := at_time m hm
  have hj : atTime m + 1 = m.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  conv_lhs => rw [← hj,reward_step]
  have he : emit (atTime m) = 1 := by simp [emit,hs]
  rw [he,hj,Nat.cast_one]
  have hp := partialSum_succ 4 (m-1)
  rw [Nat.sub_add_cancel hm] at hp
  linarith only [hp,hr]

theorem reward_lt (k : ℕ) : reward k < γ := by
  have h₁ := partialSum_add_remainder (show (1:ℝ) < 4 by norm_num) (k+1)
  have h₂ := remainder_pos (show (1:ℝ) < 4 by norm_num) (k+1)
  have h₃ := reward_factorial (k+1) (by omega)
  have h₄ := reward_mono ((Nat.le_succ k).trans (Nat.self_le_factorial (k+1)))
  unfold γ
  linarith only [h₁,h₂,h₃,h₄]

theorem reward_approach {v : ℝ} (hv : v < γ) : ∃ k, v < reward k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(γ-v))
  have hp : 0 < γ-v := sub_pos.mpr hv
  have hmpos : 0 < m := (Nat.cast_pos (α := ℝ)).mp ((by positivity : 0 < 1/(γ-v)).trans hm)
  have hbase : (m:ℝ) < (4:ℝ)^m.factorial := by
    have hi : m < 4^m.factorial :=
      (Nat.self_le_factorial m).trans_lt (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (by decide) _))
    exact_mod_cast hi
  have hpow : (4:ℝ)^m.factorial ≤ ((4:ℝ)^m.factorial)^m :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) hmpos.ne'
  have htail := (one_div_lt (by positivity : 0 < ((4:ℝ)^m.factorial)^m) hp).mpr
    (hm.trans (hbase.trans_le hpow))
  have h₁ := partialSum_add_remainder (show (1:ℝ) < 4 by norm_num) m
  have h₂ := remainder_lt m (show (2:ℝ) ≤ 4 by norm_num)
  have h₃ := reward_factorial m hmpos
  refine ⟨m.factorial,?_⟩
  unfold γ at htail
  linarith only [h₁,h₂,h₃,htail]

theorem reward_transcendental : Transcendental ℤ (1 - γ) := by
  have ht : Transcendental ℤ (liouvilleNumber 4) := by
    simpa using (transcendental_liouvilleNumber (m := 4) (by decide))
  have h₁ : IsAlgebraic ℤ (1:ℝ) := isAlgebraic_one
  have h₄ : IsAlgebraic ℤ (4:ℝ) := by simpa using (isAlgebraic_nat (R := ℤ) (A := ℝ) 4)
  intro h
  apply ht
  have h' := (h₁.sub h).add h₄.inv
  convert h' using 1
  unfold γ
  ring

end
end RankClock
