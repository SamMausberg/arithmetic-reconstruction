import Arithmetic.Rank.Decidability.RankSigmaApproximation
import Arithmetic.Rank.Decidability.RankStrictEnumerable

/-!
A fixed search box emits no further pulses after a computable initial
segment when the coded computation diverges on zero. If that computation
halts, the box emits infinitely often. This yields a strict gap exactly
in the halting case.
-/
namespace RankUniversal
open Primrec
noncomputable section

namespace Search
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)

def trial (x : Fin 3 → ℕ) := universal (ask (x 0) 0 (x 2))

theorem trial_prim : Primrec trial := by
  have h (i : Fin 3) : Primrec (fun x : Fin 3 → ℕ => x i) :=
    fin_app.comp Primrec.id (const i)
  have hh : Primrec (fun x : Fin 3 → ℕ => ask (x 0) 0 (x 2)) := by
    apply fin_assemble
    intro i
    unfold ask
    split_ifs
    · exact h 0
    · exact const 0
    · exact h 2
  exact universal_prim.comp hh

theorem trial_zero (e a t : ℕ) :
    trial (ask e a t) = 0 ↔ evaln t (Denumerable.ofNat Code e) 0 = none := by
  change (cond (evaln t (Denumerable.ofNat Code e) 0).isSome 1 0 : ℕ) = 0 ↔ _
  cases evaln t (Denumerable.ofNat Code e) 0 <;> simp

theorem trial_hole (e : ℕ) : Hole trial e ↔ ¬ Halt e := by
  unfold Hole Halt
  simp only [trial_zero,nonhalt_iff]
  simp

variable {b : Box (Fin 3)} (hb : b.Computes trial)
include hb

theorem no_pulse {e : ℕ} (h : ¬ Halt e) (j : ℕ) :
    bit b e (j+1) ≠ 0 := by
  have h₀ (t : ℕ) : trial (ask e 0 t) = 0 :=
    (trial_zero _ _ _).mpr ((nonhalt_iff _ _).mp h t)
  have hm : track b e (j+1) ≤ 0 := by
    obtain ⟨l,hl,d,he⟩ := boundary hb e (j+1)
    apply (track_mono b e hl).trans
    unfold track
    rw [he]
    exact pair_le trial e h₀ _
  intro h'
  rw [track_step,if_pos h'] at hm
  omega

theorem early_stop {e : ℕ} (hn : ¬ Halt e) (j : ℕ) (hj : e+2 ≤ j) :
    ((search b).closed e).emit j = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [show j = e+1+(k+1) by omega]
  exact ((search b).emission e (k+1)).mpr (no_pulse hb hn k)

def cutoff (e : ℕ) := (e+2).factorial+1

theorem stopped {e : ℕ} (hn : ¬ Halt e) (j : ℕ) (hj : cutoff e ≤ j) :
    ((search b).closed e).slow.emit j = 0 := by
  unfold cutoff at hj
  cases j with
  | zero => omega
  | succ j =>
    have hm : e+2 ≤ Factorial.count j :=
      (Factorial.count_after (e+1)).symm.le.trans (Factorial.count_mono (Nat.le_of_succ_le_succ hj))
    rw [Machine.slow_emit,early_stop hb hn _ hm,mul_zero]

theorem running {e : ℕ} (he : Halt e) :
    ¬ ((search b).closed e).slow.Quiet := by
  rw [Machine.slow_quiet,Box.closed_quiet,correct hb,trial_hole]
  exact not_not.mpr he

theorem payoff (e : ℕ) :
    ((search b).closed e).slow.reward (cutoff e) < ((search b).closed e).slow.value ↔ Halt e := by
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    apply ((search b).closed e).slow.value_lub.2
    rintro _ ⟨j,rfl⟩
    exact Machine.no_emission _ (fun i hi _ => stopped hb hn i hi)
  · intro he
    exact Machine.strict_reward _ (running hb he) _

omit hb in
theorem factorial_prim : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n a : ℕ => (n+1)*a) :=
    Primrec₂.mk (nat_mul.comp (nat_add.comp fst (const 1)) snd)
  apply (nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => dsimp only; rw [ih,Nat.factorial_succ]

omit hb in
theorem cutoff_prim : Primrec cutoff :=
  nat_add.comp (factorial_prim.comp (nat_add.comp Primrec.id (const 2))) (const 1)

end Search

namespace Box
variable (d : Box Unit)

def DetectsHalt : Prop :=
  ∀ e, (d.closed e).slow.reward (Search.cutoff e) < (d.closed e).slow.value ↔ Halt e

theorem exists_detector : ∃ d : Box Unit, d.DetectsHalt := by
  obtain ⟨b,hb⟩ := Box.realizes_primrec Search.trial_prim
  exact ⟨Search.search b,Search.payoff hb⟩

theorem approximation_eq (B : ℕ → ℕ) (e k : ℕ) :
    (d.approximant B e k:ℝ)/4^k = (B e:ℝ)+(1-(d.closed e).slow.reward k) := by
  have h : d.numerator e k ≤ (B e+1)*4^k := by
    rw [add_mul,one_mul]
    have := d.numerator_bound e k
    omega
  rw [approximant,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity),reward_eq]
  ring

end Box
end
end RankUniversal
