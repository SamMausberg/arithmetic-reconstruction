import Arithmetic.Rank.Fields.RankPrimeSearch

/-!
At the first tick after the input is loaded, the search box sets
its pulse register to one. Thus each characteristic has a sharply
located first missing digit, independently of the selected set.
-/
namespace RankUniversal.Calendar
open Search Machine
noncomputable section

def cutoff (m : ℕ) := (m+1).factorial

variable (b : Box Unit)

theorem early_emit {e t : ℕ} (ht : t ≤ e+1) :
    (b.closed e).emit t = 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    have he : (b.closed e).run (t+1) (b.cell e b.answer) = 0 := by
      change Rule.val t ((b.closed e).run t) (b.load e (.inr (some b.answer))) = 0
      rw [Box.load,Rule.val,b.chain_ready,if_neg (show ¬ e < t by omega),if_pos rfl,Rule.val]
    exact (Machine.emit_one _ _).mpr ⟨he,he⟩

theorem first_miss (c : Box (Fin 3)) (e : ℕ) :
    ((search c).closed e).emit (e+2) = 0 :=
  ((search c).emission e 1).mpr (by exact Nat.one_ne_zero)

abbrev initial := (model b false).slow
abbrev positive (m : ℕ) := (b.closed (m-2)).slow

theorem contained (m j : ℕ) : (positive b m).emit j ≤ (initial b).emit j := by
  cases j with
  | zero => exact le_refl 1
  | succ j =>
    rw [positive,initial,slow_emit,slow_emit,zero_emit]
    exact Nat.mul_le_mul_left _ (Machine.emit_le _ _)

theorem common_digit {m : ℕ} (hm : 2 ≤ m) (j : ℕ) (hj : j < cutoff m) :
    (positive b m).emit j = (initial b).emit j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [positive,initial,slow_emit,slow_emit,zero_emit]
    by_cases he : RankClock.emit j = 1
    · have hl : Factorial.count j < m := by
        by_contra! hh
        apply hj.not_ge
        rw [event_time he]
        exact Nat.factorial_le (Nat.succ_le_succ hh)
      rw [early_emit b (by omega)]
    · have h := RankClock.emit_le j
      rw [show RankClock.emit j = 0 by omega,zero_mul,zero_mul]

theorem difference_digit (c : Box (Fin 3)) {m : ℕ} (hm : 2 ≤ m) :
    (positive (search c) m).emit (cutoff m) = 0 ∧
    (initial (search c)).emit (cutoff m) = 1 := by
  have he : cutoff m = RankClock.atTime (m+1) + 1 :=
    (Nat.sub_add_cancel (Nat.factorial_pos _)).symm
  rw [he,positive,initial,slow_emit,slow_emit,zero_emit,
    Factorial.at_event _ (Nat.succ_pos _),Factorial.count_event _ (Nat.succ_pos _),
    Nat.succ_sub_one,one_mul,one_mul]
  refine ⟨?_,rfl⟩
  have h := first_miss c (m-2)
  rw [Nat.sub_add_cancel hm] at h
  exact h

theorem common_prefix {m : ℕ} (hm : 2 ≤ m) :
    (positive b m).reward (cutoff m) = (initial b).reward (cutoff m) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [common_digit b hm i (Finset.mem_range.mp hi)]

theorem payoff_gap {ι κ : Type*} (u : Machine ι) (v : Machine κ)
    (h : ∀ j, u.emit j ≤ v.emit j) (k : ℕ) :
    v.reward k - u.reward k ≤ v.value - u.value := by
  have he : Monotone (fun j => v.reward j - u.reward j) := by
    apply monotone_nat_of_le_succ
    intro j
    dsimp only
    rw [Machine.reward_step,Machine.reward_step]
    have hd := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (h j))
        (show (0:ℝ) ≤ 4^(j+1) by positivity)
    linarith only [hd]
  have hl : u.value ≤ v.value - (v.reward k - u.reward k) := by
    apply u.value_lub.2
    rintro _ ⟨j,rfl⟩
    have hm := u.reward_mono (le_max_left j k)
    have hh := he (le_max_right j k)
    dsimp only at hh
    linarith only [hm,hh,(v.error_bound (max j k)).1]
  linarith only [hl]

theorem sharp_gap (c : Box (Fin 3)) {m : ℕ} (hm : 2 ≤ m) :
    1/4^(cutoff m+1) ≤ (initial (search c)).value - (positive (search c) m).value ∧
    (initial (search c)).value - (positive (search c) m).value ≤ 1/(3*4^cutoff m) := by
  constructor
  · apply le_trans _ (payoff_gap _ _ (contained (search c) m) (cutoff m+1))
    obtain ⟨hu,hv⟩ := difference_digit c hm
    rw [Machine.reward_step,Machine.reward_step,hu,hv,common_prefix _ hm]
    simp
  · have h := ((positive (search c) m).error_bound (cutoff m)).1
    rw [common_prefix _ hm] at h
    linarith only [h,((initial (search c)).error_bound (cutoff m)).2]

theorem strictly_growing (c : Box (Fin 3)) {m n : ℕ} (hm : 2 ≤ m) (h : m < n) :
    (positive (search c) m).value < (positive (search c) n).value := by
  have hh : cutoff m + 1 ≤ cutoff n := by
    apply Nat.succ_le_of_lt
    apply lt_of_lt_of_le _ (Nat.factorial_le (Nat.succ_le_succ h))
    rw [Nat.factorial_succ (m+1)]
    exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
  have hl : (1:ℝ)/(3*4^cutoff n) < 1/4^(cutoff m+1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hh)
      (lt_mul_of_one_lt_left (by positivity) (by norm_num))
  linarith only [hl,(sharp_gap c hm).1,(sharp_gap c (hm.trans h.le)).2]

end
end RankUniversal.Calendar
