import Arithmetic.Rank.Decidability.RankSigmaGaps
import Arithmetic.Rank.Decidability.RankSigmaDelay

/-!
Simulate a program one step per factorial event. Time reads use a virtual
clock. A single bit reports the simulated emission on the following step.
-/
namespace RankUniversal.Machine
open Rule
open RankClock (atTime)

abbrev Slowed (ι : Type*) := Reg ⊕ ι ⊕ Bool

variable {ι : Type*} (p : Machine ι)

def clock (r : Reg) : Slowed ι := Sum.inl r
def old (i : ι) : Slowed ι := Sum.inr (Sum.inl i)
def timer : Slowed ι := Sum.inr (Sum.inr false)
def flag : Slowed ι := Sum.inr (Sum.inr true)

def gate (y n : Rule (Slowed ι)) : Rule (Slowed ι) :=
  branch (clock .phase) (branch (clock .batch) y n) n

def slowStep : Slowed ι → Rule (Slowed ι)
  | .inl r => rename clock time (Factorial.p.update r)
  | .inr (.inl i) => gate (rename old (copy timer) (p.update i)) (copy (old i))
  | .inr (.inr false) => gate (inc timer) (copy timer)
  | .inr (.inr true) =>
    gate (branch (old p.first) (branch (old p.second) zero one) one) one

def slow : Machine (Slowed ι) := ⟨p.slowStep,flag,flag⟩

theorem slow_clock (j : ℕ) : p.slow.run j ∘ clock = Factorial.p.run j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    change val j (p.slow.run j) (rename clock time (Factorial.p.update i)) = _
    rw [rename_val,ih]
    rfl

theorem gate_val (j : ℕ) (y n : Rule (Slowed ι)) :
    val j (p.slow.run j) (gate y n) =
      if RankClock.emit j = 1 then val j (p.slow.run j) y else val j (p.slow.run j) n := by
  have he (r : Reg) : p.slow.run j (clock r) = Factorial.p.run j r :=
    congrFun (p.slow_clock j) r
  simp only [← Factorial.emission,Factorial.p.emit_one]
  change _ = if Factorial.p.run j Reg.phase = 0 ∧ Factorial.p.run j Reg.batch = 0 then _ else _
  simp only [gate,val,he]
  split_ifs <;> simp_all

theorem slow_time (j : ℕ) : p.slow.run j timer = Factorial.count j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change val j (p.slow.run j) (gate (inc timer) (copy timer)) = _
    rw [p.gate_val,Factorial.count,val,val,ih]
    split
    · congr 1; omega
    · have := RankClock.emit_le j; omega

theorem slow_old (j : ℕ) : p.slow.run j ∘ old = p.run (Factorial.count j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    change val j (p.slow.run j)
      (gate (rename old (copy timer) (p.update i)) (copy (old i))) = _
    rw [p.gate_val,rename_val,val,p.slow_time,ih,Factorial.count]
    split
    next h => rw [h,run]
    next h =>
      have he : RankClock.emit j = 0 := by have := RankClock.emit_le j; omega
      rw [he,add_zero,val]
      exact congrFun ih i

theorem slow_emit (j : ℕ) :
    p.slow.emit (j+1) = RankClock.emit j * p.emit (Factorial.count j) := by
  have he (i : ι) : p.slow.run j (old i) = p.run (Factorial.count j) i := congrFun (p.slow_old j) i
  have hflag : p.slow.run (j+1) flag =
      if RankClock.emit j = 1 then
        val j (p.slow.run j) (branch (old p.first) (branch (old p.second) zero one) one)
      else 1 := p.gate_val _ _ one
  change (if p.slow.run (j+1) flag = 0 ∧ p.slow.run (j+1) flag = 0 then 1 else 0) = _
  rw [hflag]
  by_cases h : RankClock.emit j = 1
  · by_cases h₁ : p.run (Factorial.count j) p.first = 0 <;>
      by_cases h₂ : p.run (Factorial.count j) p.second = 0 <;>
        simp [h,val,he,h₁,h₂,emit]
  · have he' : RankClock.emit j = 0 := by have := RankClock.emit_le j; omega
    simp [he']

theorem slow_sparse : p.slow.Sparse := by
  intro n
  refine ⟨(n+1).factorial+1,Nat.succ_pos _,?_⟩
  intro j hj hd
  cases j with
  | zero => omega
  | succ j =>
    rw [slow_emit,Factorial.gap n j (by omega) hd,zero_mul]

theorem slow_quiet : p.slow.Quiet ↔ p.Quiet := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,fun j hj => ?_⟩
    have hm := Nat.succ_pos j
    have hi : k ≤ atTime (j+1) + 1 := by
      rw [atTime,Nat.sub_add_cancel (Nat.factorial_pos _)]
      exact (hj.trans (Nat.le_succ _)).trans (Nat.self_le_factorial _)
    have he := h _ hi
    rw [slow_emit,Factorial.at_event _ hm,Factorial.count_event _ hm,Nat.succ_sub_one,
      one_mul] at he
    exact he
  · rintro ⟨k,h⟩
    refine ⟨(k+1).factorial+1,?_⟩
    rintro (_|j) hj
    · omega
    · have hm : k ≤ Factorial.count j :=
        (Nat.le_succ k).trans ((Factorial.count_after k).symm.le.trans
          (Factorial.count_mono (by omega)))
      rw [slow_emit,h _ hm,mul_zero]

theorem slowed_attainment (K : Type*) [Field K] :
    (∃ w, IsLeast (NCPoly.costs K (Polynomial.objective p.slow)) w) ↔ p.Quiet :=
  (p.slow.attainment_iff K p.slow_sparse).trans p.slow_quiet

end RankUniversal.Machine
