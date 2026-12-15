import Arithmetic.Rank.Fields.RankPrimePolynomial

/-!
The exact integer clock and reader capacities. The reader is a
terminating, rounded backward recurrence. It is independent of tag
length or any cutoff chosen for the proof.
-/
namespace RankUniversal.Calendar
open Finset
open RankClock (count earlier starting Match count_twice count_earlier count_sum_type labels
  match_exists starting_iff count_sum)
noncomputable section

def capacity (n j : ℕ) := n / 2^(j+1)

theorem capacity_start (n : ℕ) : 2*capacity n 0 ≤ n := by
  rw [capacity,pow_one]
  omega

theorem capacity_step (n j : ℕ) : capacity n (j+1) = capacity n j / 2 := by
  rw [capacity,capacity,Nat.div_div_eq_div_mul,pow_succ _ (j+1)]

theorem capacity_vanish {j k n : ℕ} (hn : n ≤ 2^k) (hj : k ≤ j) : capacity n j = 0 :=
  Nat.div_eq_of_lt (hn.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2)
    (Nat.lt_succ_of_le hj)))

theorem capacity_sum (n k : ℕ) : ∑ j ∈ range k, capacity n j ≤ n := by
  suffices ∑ j ∈ range k, capacity n j + n / 2^k ≤ n from (Nat.le_add_right _ _).trans this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,capacity,pow_succ,←Nat.div_div_eq_div_mul]
    omega

variable {ι : Type*} (q : Machine ι)

def read (j m : ℕ) : ℕ :=
  if m = 0 then 0 else (q.emit j*m + read (j+1) (m/2))/2
termination_by m
decreasing_by omega

theorem read_le (j m : ℕ) : read q j m ≤ m := by
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    rw [read]
    split
    · omega
    · have := ih (m/2) (by omega) (j+1)
      have := Nat.mul_le_mul_right m (q.emit_le j)
      omega

def width (n j : ℕ) := read q j (capacity n j)

theorem width_le (n j : ℕ) : width q n j ≤ capacity n j := read_le q j _

theorem width_vanish {j k n : ℕ} (hn : n ≤ 2^k) (hj : k ≤ j) : width q n j = 0 :=
  Nat.eq_zero_of_le_zero ((width_le q n j).trans (capacity_vanish hn hj).le)

theorem width_step (n j : ℕ) :
    width q n j = (q.emit j*capacity n j + width q n (j+1))/2 := by
  rw [width,read,width,capacity_step]
  split
  next h => simp [h,show read q (j+1) 0 = 0 by rw [read]; simp]
  · rfl

theorem width_sum (n k : ℕ) : ∑ j ∈ range k, width q n j ≤ n :=
  (sum_le_sum (fun j _ => width_le q n j)).trans (capacity_sum n k)

theorem width_reward {n k : ℕ} (hn : n ≤ 2^k) :
    (width q n 0:ℝ) ≤ n*q.reward k := by
  have h (j : ℕ) : 2*(width q n j:ℝ) ≤ (n:ℝ)*q.emit j / 2^(j+1) + width q n (j+1) := by
    have hi : 2*width q n j ≤ q.emit j*capacity n j + width q n (j+1) := by
      rw [width_step q n j]
      omega
    have ht : (capacity n j:ℝ) ≤ (n:ℝ)/2^(j+1) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (2^(j+1))
    have he := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (q.emit j))
    rw [div_mul_eq_mul_div] at he
    rw [mul_comm (q.emit j)] at hi
    refine le_trans ?_ (add_le_add_right he _)
    exact_mod_cast hi
  have accum (i : ℕ) :
      (width q n 0:ℝ) ≤ n*q.reward i + (width q n i:ℝ)/2^i := by
    induction i with
    | zero => simp [q.reward_zero]
    | succ i ih =>
      refine ih.trans ?_
      rw [q.reward_step,mul_add,add_assoc,mul_div_assoc']
      exact add_le_add_left (RankClock.split_term i (h i)) _
  simpa only [width_vanish q hn (le_refl k),Nat.cast_zero,zero_div,add_zero] using accum k

theorem layout {n k : ℕ} (hn : n ≤ 2^k) :
    ∃ l : Layout q k (Fin n), count l.b 0 = width q n 0 := by
  obtain ⟨a,ha⟩ := labels k _ (capacity n) (capacity_sum n k) (fun _ h => capacity_vanish hn h)
  obtain ⟨b,hb⟩ := labels k _ (width q n) (width_sum q n k) (fun _ h => width_vanish q hn h)
  have h₁ : Nonempty (Match (RankClock.twice (starting ∘ a))
      (fun _ : Fin n => some 0)) := by
    apply match_exists
    intro j
    rw [count_twice]
    by_cases hj : j = 0
    · subst j
      have h' : count (starting ∘ a) 0 = count a 0 := by simp [count_sum,starting_iff]
      rw [h',ha]
      simpa [count_sum] using capacity_start n
    · simp [count_sum,starting_iff,hj]
  have h₂ : Nonempty (Match (RankClock.twice (earlier ∘ a)) a) := by
    apply match_exists
    intro j
    rw [count_twice,count_earlier,ha,ha,capacity_step]
    omega
  have h₃ : Nonempty (Match (RankClock.twice b) (Sum.elim (q.emitting ∘ a) (earlier ∘ b))) := by
    apply match_exists
    intro j
    rw [count_twice,count_sum_type,q.count_emitting,count_earlier,ha,hb,hb,width_step q n j]
    omega
  refine ⟨⟨a,b,?_,?_,Classical.choice h₁,Classical.choice h₂,Classical.choice h₃⟩,hb 0⟩
  · intro i j hij
    have h := count_pos hij
    by_contra! hj
    rw [ha,capacity_vanish hn hj] at h
    omega
  · intro i j hij
    have h := count_pos hij
    by_contra! hj
    rw [hb,width_vanish q hn hj] at h
    omega

end
end RankUniversal.Calendar
