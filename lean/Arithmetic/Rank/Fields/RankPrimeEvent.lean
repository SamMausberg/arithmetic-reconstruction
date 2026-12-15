import Arithmetic.Rank.Fields.RankPrimeSchedule
import Arithmetic.Rank.Decidability.RankSigmaRunning
import Mathlib.Data.Nat.Prime.Nth

/-!
The kth factorial tick occurs at step k!-1. A field of characteristic p
therefore answers "hit" at that tick exactly when k ≥ p. This supplies
the unary input p-2 without any input-dependent chain in the device.
-/
namespace RankUniversal.Calendar
open RankClock (atTime)
open Factorial

theorem event_time {j : ℕ} (h : RankClock.emit j = 1) :
    j+1 = (count j+1).factorial := by
  let k := atTime (count j+1)
  have hk : RankClock.emit k = 1 := at_event _ (Nat.succ_pos _)
  have he : count k = count j := count_event _ (Nat.succ_pos _)
  have hjk : j = k := by
    rcases lt_trichotomy j k with hl|heq|hl
    · have ha := count_mono (Nat.succ_le_of_lt hl)
      rw [count,h] at ha
      omega
    · exact heq
    · have ha := count_mono (Nat.succ_le_of_lt hl)
      rw [count,hk] at ha
      omega
  exact (congrArg (·+1) hjk).trans (Nat.sub_add_cancel (Nat.factorial_pos _))

theorem prime_event {p j : ℕ} (hp : Nat.Prime p) (hj : RankClock.emit j = 1) :
    p ∣ j+1 ↔ p-2 < count j := by
  have factor (k : ℕ) : p ∣ k.factorial → p ≤ k := by
    induction k with
    | zero => exact fun h => False.elim (hp.not_dvd_one h)
    | succ k ih =>
      rw [Nat.factorial_succ,hp.dvd_mul]
      exact fun h => h.elim (Nat.le_of_dvd (Nat.succ_pos _))
        (fun hh => (ih hh).trans (Nat.le_succ _))
  rw [event_time hj]
  have := hp.two_le
  exact ⟨fun h => by have := factor _ h; omega,fun h => Nat.dvd_factorial hp.pos (by omega)⟩

theorem gate_projection {ι : Type*} (j : ℕ) (v : Machine.Slowed ι → ℕ)
    (h : v ∘ Machine.clock = Factorial.p.run j) (y n : Rule (Machine.Slowed ι)) :
    Rule.val j v (Machine.gate y n) =
      if RankClock.emit j = 1 then Rule.val j v y else Rule.val j v n := by
  have he (i : Reg) : v (Machine.clock i) = Factorial.p.run j i := congrFun h i
  simp only [← Factorial.emission,Factorial.p.emit_one]
  change _ = if Factorial.p.run j Reg.phase = 0 ∧ Factorial.p.run j Reg.batch = 0 then _ else _
  simp only [Machine.gate,Rule.val,he]
  split_ifs <;> simp_all

end RankUniversal.Calendar
