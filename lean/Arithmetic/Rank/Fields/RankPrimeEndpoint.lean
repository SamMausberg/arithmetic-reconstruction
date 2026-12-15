import Arithmetic.Rank.Fields.RankPrimeMask

namespace RankUniversal.Calendar
open Rule Machine
noncomputable section

theorem tick_cut {m j : ℕ} (hm : m.Prime) (hj : RankClock.emit j = 1) :
    m ∣ j+1 ↔ m.factorial ≤ j+1 := by
  rw [prime_event hm hj,event_time hj,←not_lt,Nat.factorial_lt (Nat.succ_pos _)]
  have := hm.two_le
  omega

variable (b : Box Unit)

theorem silent_emit (j : ℕ) : (silent b).emit (j+1) = 0 := by
  rw [silent,guard_emit _ _ rfl,initial,gate_val,slow_emit]
  split
  · simp [val]
  next h =>
    have := RankClock.emit_le j
    simp [show RankClock.emit j = 0 by omega]

theorem silent_value : (silent b).value = 1/4 := by
  have he : (silent b).reward 1 = 1/4 := by
    rw [Machine.reward_step,Machine.reward_zero,show (silent b).emit 0 = 1 from rfl]
    norm_num
  rw [←he]
  refine le_antisymm ((silent b).value_lub.2 ?_) ((silent b).error_bound 1).1
  rintro _ ⟨j,rfl⟩
  apply Machine.no_emission
  rintro (_|i) hi _
  · omega
  · exact silent_emit b i

variable {m : ℕ} (hm : m.Prime)
include hm

theorem active_emit (j : ℕ) : (active b m).emit (j+1) =
    if m.factorial ≤ j+1 then (positive b m).emit (j+1) else 0 := by
  rw [active,guard_emit _ _ rfl,mask_val b hm]
  by_cases h : RankClock.emit j = 1
  · by_cases he : m.factorial ≤ j+1 <;> simp [h,tick_cut hm h,he]
  · have := RankClock.emit_le j
    simp [positive,slow_emit,show RankClock.emit j = 0 by omega]

theorem active_after (j : ℕ) (hj : m.factorial ≤ j) :
    (active b m).emit j = (positive b m).emit j := by
  cases j with
  | zero => exact rfl
  | succ j => rw [active_emit b hm,if_pos hj]

theorem active_quiet : (active b m).Quiet ↔ (positive b m).Quiet := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨m.factorial+k,fun i hi => ?_⟩
    rw [←active_after b hm i (by omega)]
    exact h i (by omega)
  · rintro ⟨k,h⟩
    refine ⟨m.factorial+k,fun i hi => ?_⟩
    rw [active_after b hm i (by omega)]
    exact h i (by omega)

theorem active_sparse : (active b m).Sparse := by
  intro r
  obtain ⟨k,hk,h⟩ := (b.closed (m-2)).slow_sparse r
  refine ⟨k,hk,fun j hj hx => ?_⟩
  cases j with
  | zero => omega
  | succ j => rw [active_emit b hm,positive,h _ hj hx]; simp

theorem active_first : (active b m).emit m.factorial = 1 := by
  rw [active_after b hm _ le_rfl,positive,show m.factorial = RankClock.atTime m + 1
    from (Nat.sub_add_cancel (Nat.factorial_pos m)).symm]
  rw [slow_emit,Factorial.at_event m hm.pos,Factorial.count_event m hm.pos,
    early_emit b (by omega),one_mul]

theorem active_initial : (active b m).reward m.factorial = 1/4 := by
  have h₁ : (active b m).reward 1 = 1/4 := by
    rw [Machine.reward_step,Machine.reward_zero,show (active b m).emit 0 = 1 from rfl]
    norm_num
  rw [←h₁]
  refine le_antisymm (Machine.no_emission _ ?_) ((active b m).reward_mono (Nat.factorial_pos _))
  rintro (_|j) hj hm'
  · omega
  · rw [active_emit b hm,if_neg hm'.not_ge]

theorem active_gap :
    1/4^(m.factorial+1) ≤ (active b m).value - 1/4 ∧
    (active b m).value - 1/4 ≤ 1/(3*4^m.factorial) := by
  have hl := ((active b m).error_bound (m.factorial+1)).1
  have hu := ((active b m).error_bound m.factorial).2
  rw [Machine.reward_step,active_first b hm,Nat.cast_one,active_initial b hm] at hl
  rw [active_initial b hm] at hu
  constructor <;> linarith only [hl,hu]

theorem active_decreasing {n : ℕ} (hn : n.Prime) (h : m < n) :
    (active b n).value < (active b m).value := by
  have hh : m.factorial + 1 ≤ n.factorial := Nat.factorial_lt_of_lt hm.pos h
  have hl : (1:ℝ)/(3*4^n.factorial) < 1/4^(m.factorial+1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hh)
      (lt_mul_of_one_lt_left (by positivity) (by norm_num))
  linarith only [hl,(active_gap b hm).1,(active_gap b hn).2]

end
end RankUniversal.Calendar
