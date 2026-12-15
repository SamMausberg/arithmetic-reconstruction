import Arithmetic.Rank.Machines.RankTapeGraph
import Arithmetic.Rank.Fields.RankPrimeIndex
import Mathlib.NumberTheory.Bertrand

/-!
Run each synchronous writer at factorial speed, latching the three
current flags at its (physical) update. Bertrand supplies primes in
every interval of constant logical time, including the first two
intervals separately.
-/
namespace RankUniversal.Cells
open Tape Rule
open scoped Classical
noncomputable section

namespace Delay
variable {ι : Type*} (p : Writer ι)

abbrev Reg (ι : Type*) := Machine.Slowed ι ⊕ Option ι

def source : Machine.Slowed ι → Reg ι := Sum.inl
def lamp (i : ι) : Reg ι := .inr (some i)

def change : Reg ι → Rule (Reg ι)
  | .inl u => rename source time (p.base.slow.update u)
  | .inr none => zero
  | .inr (some i) => rename source time (Machine.gate (copy (Machine.old i)) zero)

def machine : Machine (Reg ι) := ⟨change p,.inr none,.inr none⟩

def delay : Writer (Reg ι) where
  base := machine p
  ready j := by apply ((machine p).emit_one j).mpr; cases j <;> exact ⟨rfl,rfl⟩
  publish := lamp p.publish
  put := lamp p.put
  digit := lamp p.digit

theorem underlying (t : ℕ) :
    (machine p).run t ∘ source = p.base.slow.run t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    change val t ((machine p).run t) (rename source time (p.base.slow.update i)) = _
    rw [rename_val,ih]
    rfl

theorem latched (i : ι) (t : ℕ) :
    (delay p).flag (lamp i) (t+1) ↔ RankClock.emit t = 1 ∧ p.flag i (Factorial.count t) := by
  change val t ((machine p).run t)
    (rename source time (Machine.gate (copy (Machine.old i)) zero)) ≠ 0 ↔ _
  rw [rename_val,underlying,val,p.base.gate_val,val,val]
  have he := congrFun (p.base.slow_old t) i
  rw [Function.comp_apply] at he
  by_cases h : RankClock.emit t = 1 <;> simp [h,he,Writer.flag]

theorem simulated (t : ℕ) : (delay p).state (t+1) = p.state (Factorial.count t) := by
  induction t with
  | zero =>
    have he (i : Reg ι) : ¬ (delay p).flag i 0 := fun h => h rfl
    rw [Writer.state,Writer.advance,if_neg (he (delay p).publish),if_neg (he (delay p).put)]
    rfl
  | succ t ih =>
    rw [Writer.state,ih,Factorial.count]
    have hs (i : ι) := latched p i t
    by_cases h : RankClock.emit t = 1
    · rw [h,Writer.state]
      have hp : (delay p).flag (delay p).publish (t+1) ↔ p.flag p.publish (Factorial.count t) :=
        (hs p.publish).trans (and_iff_right h)
      have hu : (delay p).flag (delay p).put (t+1) ↔ p.flag p.put (Factorial.count t) :=
        (hs p.put).trans (and_iff_right h)
      have hd : (delay p).flag (delay p).digit (t+1) ↔ p.flag p.digit (Factorial.count t) :=
        (hs p.digit).trans (and_iff_right h)
      simp only [Writer.advance,hp,hu,hd]
    · have hz : RankClock.emit t = 0 := by have := RankClock.emit_le t; omega
      rw [hz,add_zero]
      simp only [Writer.advance,show (delay p).publish = lamp p.publish from rfl,
        show (delay p).put = lamp p.put from rfl,hs,h,false_and,if_false]

theorem prime_hit (j : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ Factorial.count (p-2) = j := by
  by_cases h : j < 2
  · interval_cases j
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (j.factorial + 1) (by omega)
  have h₀ : j.factorial ≤ p-2 := by omega
  have h₁ : p-2 ≤ RankClock.atTime (j+1) := by
    unfold RankClock.atTime
    rw [Nat.factorial_succ]
    have hm := Nat.mul_le_mul_right j.factorial (show 3 ≤ j+1 by omega)
    have := Nat.factorial_pos j
    omega
  have hc : Factorial.count j.factorial = j := by
    cases j with
    | zero => omega
    | succ j => exact Factorial.count_after j
  refine ⟨p,hp,le_antisymm ?_ ?_⟩
  · exact (Factorial.count_mono h₁).trans_eq (Factorial.count_event _ (Nat.succ_pos j))
  · exact hc.symm.trans_le (Factorial.count_mono h₀)

theorem count_le (t : ℕ) : Factorial.count t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Factorial.count]
    exact Nat.add_le_add ih (RankClock.emit_le t)

theorem count_tendsto : Filter.Tendsto Factorial.count Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro j
  filter_upwards [Filter.eventually_ge_atTop (j+1).factorial] with t ht
  exact ((Nat.le_succ j).trans_eq (Factorial.count_after j).symm).trans (Factorial.count_mono ht)

end Delay
end
end RankUniversal.Cells
