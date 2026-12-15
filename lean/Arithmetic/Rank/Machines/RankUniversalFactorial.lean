import Arithmetic.Rank.Machines.RankUniversalMachine
import Arithmetic.Rank.Machines.RankClockArithmetic
import Mathlib.Tactic.DeriveFintype

/-!
The factorial schedule with four registers of size at most the time.
The machine counts down equal batches. At each emission the number of
batches increases by one and the new batch length equals time plus one.
-/
namespace RankUniversal

inductive Reg where
  | phase | batch | span | era
  deriving DecidableEq, Fintype, Repr

namespace Factorial
open Reg Rule

def update : Reg → Rule Reg
  | phase => branch phase (branch batch time (copy span)) (dec phase)
  | batch => branch phase (branch batch (copy era) (dec batch)) (copy batch)
  | span => branch phase (branch batch time (copy span)) (copy span)
  | era => branch phase (branch batch (inc era) (copy era)) (copy era)

def p : Machine Reg := ⟨update,phase,batch⟩

def remaining (v : Reg → ℕ) := v phase + (v span+1)*v batch

theorem remaining_zero (v : Reg → ℕ) : remaining v = 0 ↔ v phase = 0 ∧ v batch = 0 := by
  simp [remaining]

theorem schedule (j : ℕ) : RankClock.tick j = (remaining (p.run j),p.run j era + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [RankClock.tick,ih]
    let v := p.run j
    change (if remaining v = 0 then ((j+1)*(v era+1)-1,v era+1+1)
      else (remaining v-1,v era+1)) =
      (remaining (fun i => val j v (update i)), val j v (update era) + 1)
    by_cases ha : v phase = 0
    · by_cases hb : v batch = 0
      · rw [if_pos ((remaining_zero v).mpr ⟨ha,hb⟩)]
        simp only [remaining,update,val,ha,hb,if_true]
        rw [Nat.mul_add,Nat.mul_one]
        congr 1
        omega
      · rw [if_neg (by simp [remaining_zero,hb])]
        simp only [remaining,update,val,ha,hb,if_true,if_false,zero_add]
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [hk,Nat.succ_sub_one,Nat.mul_succ]
        congr 1
        omega
    · rw [if_neg (by simp [remaining_zero,ha])]
      simp only [remaining,update,val,ha,if_false]
      congr 1
      omega

theorem emission (j : ℕ) : p.emit j = RankClock.emit j := by
  simp only [Machine.emit,RankClock.emit,schedule,remaining_zero]
  rfl

theorem rewards (k : ℕ) : p.reward k = RankClock.reward k := by
  simp [Machine.reward,RankClock.reward,emission]

end Factorial
end RankUniversal
