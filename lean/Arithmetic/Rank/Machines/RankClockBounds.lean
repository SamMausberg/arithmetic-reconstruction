import Arithmetic.Rank.Machines.RankClockArithmetic

/-!
The numerical part of the clock estimate. Repeated errors are paid
by two geometric factors, one from the clock, one from the reader.
-/

namespace RankClock

theorem split_term {a b c : ℝ} (j : ℕ)
    (h : 2*a ≤ b / 2^(j+1) + c) :
    a / 2^j ≤ b / 4^(j+1) + c / 2^(j+1) := by
  have h₂ := div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(j+1))
  rw [add_div,div_div,← mul_pow, show (2:ℝ)*2 = 4 by norm_num] at h₂
  conv_lhs at h₂ => rw [pow_succ', mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h₂

theorem rank_bound (n δ e : ℕ) (h d t v : ℕ → ℕ)
    (h₀ : 2*h 0 ≤ n+2*δ) (d₀ : d 0 ≤ δ)
    (hs : ∀ j, 2*h (j+1) ≤ h j+2*δ)
    (ds : ∀ j, 2*d (j+1) ≤ d j+2*δ)
    (th : ∀ j, t j ≤ h j)
    (td : ∀ j, emit j = 0 → t j ≤ d j)
    (vs : ∀ j, 2*v j ≤ t j + v (j+1) + 2*δ)
    (vn : ∀ j, v j ≤ n) (e₀ : e ≤ v 0 + δ) :
    (e:ℝ) ≤ n*γ + 5*δ := by
  have hd (j : ℕ) : d j ≤ 2*δ := by
    induction j with
    | zero => omega
    | succ j ih => have := ds j; omega
  have hh (j : ℕ) : (h j:ℝ) ≤ n / 2^(j+1) + 2*δ := by
    induction j with
    | zero =>
      have hi : 2*(h 0:ℝ) ≤ n + 2*δ := by exact_mod_cast h₀
      rw [zero_add, pow_one]
      linarith only [hi, Nat.cast_nonneg (α := ℝ) δ]
    | succ j ih =>
      have hi : 2*(h (j+1):ℝ) ≤ (h j:ℝ) + 2*δ := by exact_mod_cast hs j
      rw [pow_succ (2:ℝ) (j+1), ← div_div]
      linarith only [hi,ih]
  have ht (j : ℕ) : (t j:ℝ) ≤ n * (emit j:ℝ) / 2^(j+1) + 2*δ := by
    by_cases he : emit j = 0
    · rw [he,Nat.cast_zero,mul_zero,zero_div,zero_add]
      exact_mod_cast (td j he).trans (hd j)
    · have he' : emit j = 1 := by have := emit_le j; omega
      rw [he',Nat.cast_one,mul_one]
      exact (Nat.cast_le.mpr (th j)).trans (hh j)
  have accum (k : ℕ) : (v 0:ℝ) - 4*δ ≤ n*reward k + ((v k:ℝ) - 4*δ) / 2^k := by
    induction k with
    | zero => simp [reward_zero]
    | succ j ih =>
      have hi : 2*(v j:ℝ) ≤ (t j:ℝ) + (v (j+1):ℝ) + 2*δ := by exact_mod_cast vs j
      have hs' : 2*((v j:ℝ)-4*δ) ≤ n * (emit j:ℝ) / 2^(j+1) +
          ((v (j+1):ℝ)-4*δ) := by linarith only [hi,ht j]
      refine ih.trans ?_
      rw [reward_step,mul_add,add_assoc,mul_div_assoc']
      exact add_le_add_left (split_term j hs') _
  have hlim : (v 0:ℝ) - 4*δ ≤ n*γ := by
    by_contra! hc
    have hp : 0 < (v 0:ℝ) - 4*δ - n*γ := sub_pos.mpr hc
    obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/((v 0:ℝ) - 4*δ - n*γ))
    have ht' : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have htail : (n:ℝ) / 2^k < (v 0:ℝ) - 4*δ - n*γ := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ hp).mp (hk.trans ht')
    have hsmall : ((v k:ℝ) - 4*δ) / 2^k ≤ (n:ℝ) / 2^k :=
      div_le_div_of_nonneg_right ((sub_le_self _ (by positivity)).trans
        (Nat.cast_le.mpr (vn k))) (by positivity)
    have hprefix := mul_le_mul_of_nonneg_left (reward_lt k).le
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [accum k,htail,hsmall,hprefix]
  have he : (e:ℝ) ≤ (v 0:ℝ) + δ := by exact_mod_cast e₀
  linarith only [he,hlim]

end RankClock
