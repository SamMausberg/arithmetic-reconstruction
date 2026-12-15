import Arithmetic.Rank.Machines.RankUniversalMachine
import Arithmetic.Rank.Machines.RankClockBounds

/-!
A quadratic loss per time level costs a fixed coefficient of 24 in
normalized rank. This coefficient is independent of the program size.
-/
namespace RankUniversal

noncomputable def allowance (j : ℕ) : ℝ := 4*(j:ℝ)^2+16*j+24

theorem allowance_pos (j : ℕ) : 0 ≤ allowance j := by unfold allowance; positivity

theorem allowance_step (j : ℕ) : 2*allowance j = allowance (j+1) + 4*budget j := by
  unfold allowance budget
  push_cast
  ring

theorem rank_bound {ι : Type*} (p : Machine ι) (γ : ℝ)
    (hγ : ∀ k, p.reward k ≤ γ) (n δ : ℕ) (h d t v : ℕ → ℕ)
    (h₀ : 2*h 0 ≤ n+2*δ) (d₀ : d 0 ≤ δ)
    (hs : ∀ j, 2*h (j+1) ≤ h j+2*budget (j+1)*δ)
    (ds : ∀ j, 2*d (j+1) ≤ d j+2*budget (j+1)*δ)
    (th : ∀ j, t j ≤ h j)
    (td : ∀ j, p.emit j = 0 → t j ≤ d j)
    (vs : ∀ j, 2*v j ≤ t j + v (j+1) + 2*budget j*δ)
    (vn : ∀ j, v j ≤ n) :
    (v 0:ℝ) ≤ n*γ + 24*δ := by
  have hd (j : ℕ) : d j ≤ 2*budget j*δ := by
    induction j with
    | zero => change d 0 ≤ 2*δ; omega
    | succ j ih =>
      have hm := Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 2 (budget_mono j))
      have := ds j
      omega
  have hh (j : ℕ) : (h j:ℝ) ≤ n / 2^(j+1) + 2*budget j*δ := by
    induction j with
    | zero =>
      have hi : 2*(h 0:ℝ) ≤ n + 2*δ := by exact_mod_cast h₀
      norm_num [budget]
      linarith only [hi, Nat.cast_nonneg (α := ℝ) δ]
    | succ j ih =>
      have hi : 2*(h (j+1):ℝ) ≤ (h j:ℝ) + 2*budget (j+1)*δ := by exact_mod_cast hs j
      have hm : 2*(budget j:ℝ)*δ ≤ 2*budget (j+1)*δ := by
        exact_mod_cast Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 2 (budget_mono j))
      rw [pow_succ (2:ℝ) (j+1), ← div_div]
      linarith only [hi,ih,hm]
  have ht (j : ℕ) : (t j:ℝ) ≤ n * (p.emit j:ℝ) / 2^(j+1) + 2*budget j*δ := by
    by_cases he : p.emit j = 0
    · rw [he,Nat.cast_zero,mul_zero,zero_div,zero_add]
      exact_mod_cast (td j he).trans (hd j)
    · have he' : p.emit j = 1 := by have := p.emit_le j; omega
      rw [he',Nat.cast_one,mul_one]
      exact (Nat.cast_le.mpr (th j)).trans (hh j)
  have accum (k : ℕ) : (v 0:ℝ) - 24*δ ≤ n*p.reward k +
      ((v k:ℝ) - allowance k*δ) / 2^k := by
    induction k with
    | zero => simp [p.reward_zero,allowance]
    | succ j ih =>
      have hi : 2*(v j:ℝ) ≤ (t j:ℝ) + (v (j+1):ℝ) + 2*budget j*δ := by
        exact_mod_cast vs j
      have hm := congrArg (fun x : ℝ => x * δ) (allowance_step j)
      have hs' : 2*((v j:ℝ)-allowance j*δ) ≤ n * (p.emit j:ℝ) / 2^(j+1) +
          ((v (j+1):ℝ)-allowance (j+1)*δ) := by linarith only [hi,ht j,hm]
      refine ih.trans ?_
      rw [p.reward_step,mul_add,add_assoc,mul_div_assoc']
      exact add_le_add_left (RankClock.split_term j hs') _
  by_contra! hc
  have hp : 0 < (v 0:ℝ) - 24*δ - n*γ := by linarith only [hc]
  obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/((v 0:ℝ) - 24*δ - n*γ))
  have ht' : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have htail : (n:ℝ) / 2^k < (v 0:ℝ) - 24*δ - n*γ := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hp).mp (hk.trans ht')
  have hsmall : ((v k:ℝ) - allowance k*δ) / 2^k ≤ (n:ℝ) / 2^k :=
    div_le_div_of_nonneg_right ((sub_le_self _
      (mul_nonneg (allowance_pos k) (Nat.cast_nonneg _))).trans
        (Nat.cast_le.mpr (vn k))) (by positivity)
  have hprefix := mul_le_mul_of_nonneg_left (hγ k) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [accum k,htail,hsmall,hprefix]

end RankUniversal
