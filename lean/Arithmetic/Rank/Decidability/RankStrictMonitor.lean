import Arithmetic.Rank.Decidability.RankStrictPulse

/-!
A second output convention: report the zero test on a fixed register
in the simulated state at every actual step of the slowed machine.
Monitoring the candidate counter detects divergence on zero by the
extremal reward 1/3.
-/
namespace RankUniversal
noncomputable section

namespace Machine
variable {ι : Type*} (p : Machine ι)

theorem value_top : p.value ≤ 1/3 := by
  have h := (p.error_bound 0).2
  simpa [reward_zero] using h

theorem top_iff : p.value = 1/3 ↔ ∀ j, p.emit j = 1 := by
  constructor
  · intro h j
    by_contra he
    have hz : p.emit j = 0 := by have := p.emit_le j; omega
    have hu := (p.error_bound (j+1)).2
    rw [p.reward_step,hz,Nat.cast_zero,zero_div,add_zero,h] at hu
    have h₁ : p.reward j + tail j ≤ 1/3 := by
      simpa [reward_zero,tail] using p.upper_mono (Nat.zero_le j)
    rw [tail_step] at h₁
    change 1/3 ≤ p.reward j + tail (j+1) at hu
    linarith only [hu,h₁,show (0:ℝ) < 1/4^(j+1) by positivity]
  · intro h
    have ht (k : ℕ) : p.reward k + tail k = 1/3 := by
      induction k with
      | zero => simp [reward_zero,tail]
      | succ k ih =>
        rw [p.reward_step,h k,Nat.cast_one,add_assoc,←tail_step]
        exact ih
    refine le_antisymm p.value_top ?_
    by_contra! hn
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr hn)
    have hs : tail n ≤ 1/((n:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hm : n+1 ≤ 4^n := Nat.lt_pow_self (by decide)
      exact_mod_cast (show n+1 ≤ 3*4^n by omega)
    linarith only [ht n,(p.error_bound n).1,hn',hs]

end Machine

namespace Box
open Machine

variable (d : Box Unit) (e : ℕ)

def monitor : Machine (Slowed (RegWithInput d e)) :=
  ⟨(d.closed e).slow.update,old (cell d e d.done),old (cell d e d.done)⟩

theorem monitor_run (j : ℕ) :
    (d.monitor e).run j = (d.closed e).slow.run j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Machine.run,Machine.run,ih]
    rfl

theorem monitor_emit (j : ℕ) :
    (d.monitor e).emit j = 1 ↔ d.trace (fun _ => e) (Factorial.count j-(e+1)) d.done = 0 := by
  have h := congrFun ((d.closed e).slow_old j) (cell d e d.done)
  change (d.closed e).slow.run j (old (cell d e d.done)) =
    (d.closed e).run (Factorial.count j) (cell d e d.done) at h
  rw [delay] at h
  unfold Machine.emit
  rw [monitor_run]
  simp only [show (d.monitor e).first = old (cell d e d.done) from rfl,
    show (d.monitor e).second = old (cell d e d.done) from rfl,h]
  simp

theorem monitored_top :
    (d.monitor e).value = 1/3 ↔ ∀ i, d.trace (fun _ => e) i d.done = 0 := by
  rw [Machine.top_iff]
  simp only [monitor_emit]
  constructor
  · intro h i
    have hh := h (e+i+1).factorial
    rw [Factorial.count_after,show e+i+1-(e+1) = i by omega] at hh
    exact hh
  · exact fun h j => h _

def DetectsDivergence (b : Box Unit) :=
  ∀ e, (b.monitor e).value = 1/3 ↔ ¬ Halt e

end Box

namespace Search

theorem detects_divergence {b : Box (Fin 3)} (hb : b.Computes trial) :
    (search b).DetectsDivergence := by
  intro e
  rw [Box.monitored_top]
  change (∀ i, track b e i = 0) ↔ ¬ Halt e
  constructor
  · intro hz
    exact (trial_hole e).mp ((correct hb e).mp
      ((silent_iff_bounded b e).mpr ⟨0,fun i => (hz i).le⟩))
  · intro hn i
    induction i with
    | zero => rfl
    | succ i ih => rw [track_step,if_neg (no_pulse hb hn i),ih]

theorem monitor_exists : ∃ b : Box Unit, b.DetectsDivergence := by
  obtain ⟨b,hb⟩ := Box.realizes_primrec trial_prim
  exact ⟨search b,detects_divergence hb⟩

end Search
end
end RankUniversal
