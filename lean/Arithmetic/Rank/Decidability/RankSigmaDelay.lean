import Arithmetic.Rank.Machines.RankUniversalFactorial

/-!
Calculus for the factorial clock used to slow down arbitrary programs.
-/
namespace RankUniversal

namespace Rule
variable {ι κ : Type*}

def rename (f : ι → κ) (timer : Rule κ) : Rule ι → Rule κ
  | .zero => .zero
  | .one => .one
  | .time => timer
  | .copy i => .copy (f i)
  | .inc i => .inc (f i)
  | .dec i => .dec (f i)
  | .branch i y n => .branch (f i) (rename f timer y) (rename f timer n)

@[simp] theorem rename_val (f : ι → κ) (timer : Rule κ) (r : Rule ι)
    (j : ℕ) (a : κ → ℕ) :
    val j a (rename f timer r) = val (val j a timer) (a ∘ f) r := by
  induction r <;> simp [rename,val, *]

end Rule

namespace Factorial
open RankClock (atTime at_time emit tick advance)

def count : ℕ → ℕ
  | 0 => 0
  | j+1 => count j + emit j

theorem count_mono : Monotone count :=
  monotone_nat_of_le_succ (fun j => by rw [count]; exact Nat.le_add_right _ _)

theorem at_event (m : ℕ) (hm : 1 ≤ m) : emit (atTime m) = 1 := by
  simp [emit,(at_time m hm).1]

theorem tick_after (m : ℕ) (hm : 1 ≤ m) :
    tick m.factorial = (m.factorial*m-1,m+1) := by
  have hj : atTime m + 1 = m.factorial := Nat.sub_add_cancel (Nat.factorial_pos m)
  have h : tick (atTime m + 1) = _ :=
    show tick (atTime m + 1) = (m.factorial*m-1,m+1) from by
      rw [tick,(at_time m hm).1,hj]
      rfl
  rw [hj] at h
  exact h

theorem before_next (m j : ℕ) (hm : 1 ≤ m) (h₀ : m.factorial ≤ j)
    (h₁ : j < atTime (m+1)) : emit j = 0 := by
  have he : atTime (m+1) = m.factorial + (m.factorial*m-1) := by
    have hp := Nat.mul_pos (Nat.factorial_pos m) hm
    unfold atTime
    rw [Nat.factorial_succ,Nat.add_mul,Nat.one_mul,Nat.mul_comm m]
    omega
  have hd : j - m.factorial < m.factorial*m-1 := by omega
  have ht := (advance (tick_after m hm) _ hd.le).1
  rw [Nat.add_sub_of_le h₀] at ht
  simp [emit,ht,Nat.sub_ne_zero_of_lt hd]

theorem count_no_event {k d : ℕ} (hkd : k ≤ d)
    (h : ∀ j, k ≤ j → j < d → emit j = 0) : count d = count k := by
  induction d, hkd using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [count,h j hj (by omega),add_zero]
    exact ih (fun i hi hi' => h i hi (by omega))

theorem count_event (m : ℕ) (hm : 1 ≤ m) : count (atTime m) = m-1 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hp := Nat.mul_pos (Nat.factorial_pos m) hm
    have hl : m.factorial ≤ atTime (m+1) := by
      unfold atTime
      rw [Nat.factorial_succ,Nat.add_mul,Nat.one_mul,Nat.mul_comm m]
      omega
    rw [count_no_event hl (fun j => before_next m j hm)]
    have hj : atTime m + 1 = m.factorial := Nat.sub_add_cancel (Nat.factorial_pos m)
    rw [←hj,count,at_event m hm,ih]
    omega

theorem count_after (m : ℕ) : count (m+1).factorial = m+1 := by
  have hj : atTime (m+1) + 1 = (m+1).factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  rw [←hj,count,at_event _ (Nat.succ_pos _),count_event _ (Nat.succ_pos _)]
  omega

theorem gap (n j : ℕ) (hn : (n+1).factorial ≤ j)
    (h : j+1 < ((n+1).factorial + 1)*n) : emit j = 0 := by
  apply before_next (n+1) j (Nat.succ_pos _) hn
  unfold atTime
  rw [Nat.factorial_succ (n+1),Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ n] at h
  have := Nat.self_le_factorial (n+1)
  omega

end Factorial
end RankUniversal
