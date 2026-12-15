import Arithmetic.Rank.Machines.RankCellsDigits
import Arithmetic.Rank.Machines.RankTapeCut

/-!
All finite words are obtained by primitive recursion, uniformly in the
program code. The limit along each row is upper semicomputable.
-/
namespace RankUniversal.Cells
open Filter Primrec Search
open scoped Topology
noncomputable section

theorem ask_prim {α : Type} [Primcodable α] {f g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun x => ask (f x) (g x) (h x)) := by
  apply fin_assemble
  intro i
  by_cases h₀ : i = 0
  · simpa only [ask,h₀,if_true] using hf
  · by_cases h₁ : i = 1
    · simpa only [ask,h₀,h₁,if_true,if_false] using hg
    · simpa only [ask,h₀,h₁,if_false] using hh

theorem pair_prim :
    Primrec₂ (fun z : ℕ × ℕ => fun i => Search.pair (trial z.1) z.2 i) := by
  let f (z : ℕ × ℕ) (p : ℕ × ℕ × ℕ) := advance (trial z.1) z.2 p.2
  have hf : Primrec₂ f := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp
      (trial_prim.comp (fst.comp fst) (ask_prim (snd.comp fst)
        (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))) (const 0))
      ((fst.comp (snd.comp snd)).pair (succ.comp (snd.comp (snd.comp snd))))
      ((succ.comp (fst.comp (snd.comp snd))).pair (const 0))
  apply (nat_rec (const (0,0)) hf).of_eq
  intro z i
  induction i with
  | zero => rfl
  | succ i ih => dsimp only; rw [ih]; rfl

theorem pulse_prim : Primrec₂ (fun z : ℕ × ℕ => pulse (trial z.1) z.2) := by
  apply Primrec₂.mk
  have hp := pair_prim
  exact Primrec.ite (Primrec.eq.comp
    (trial_prim.comp (fst.comp fst) (ask_prim (snd.comp fst)
      (fst.comp (hp.comp fst snd)) (snd.comp (hp.comp fst snd)))) (const 0))
    (const 0) (const 1)

theorem emit_prim : Primrec₂ (fun z : ℕ × ℕ => (stream (trial z.1) z.2).emit) :=
  Primrec₂.mk <| nat_mul.comp (Factorial.emit_prim.comp snd)
    (pulse_prim.comp fst (Factorial.count_prim.comp snd))

theorem num_prim : Primrec₂ (fun z : ℕ × ℕ => (stream (trial z.1) z.2).num) := by
  have h : Primrec₂ (fun (z : ℕ × ℕ) (p : ℕ × ℕ) =>
      4*p.2 + (stream (trial z.1) z.2).emit p.1) :=
    Primrec₂.mk (nat_add.comp (nat_mul.comp (const 4) (snd.comp snd))
      (emit_prim.comp fst (fst.comp snd)))
  apply (nat_rec (const 0) h).of_eq
  intro z i
  induction i with
  | zero => rfl
  | succ i ih => dsimp only; rw [ih]; rfl

theorem word_prim : Primrec₂ digitWord := by
  have h : Primrec₂ (fun e t : ℕ => 4*(stream (trial t) e).num t + 3) :=
    Primrec₂.mk <| nat_add.comp
      (nat_mul.comp (const 4) (num_prim.comp (snd.pair fst) snd)) (const 3)
  apply (nat_casesOn' (const 0) h).of_eq
  intro e t
  cases t <;> rfl

theorem uniform_upper : REPred (fun z : ℕ × ℕ => limit z.1 < Tape.rat z.2) := by
  let q (e t : ℕ) := Nat.pair (digitWord e (t+1)) (4^(t+1)-1)
  have hq : Primrec₂ q := Primrec₂.mk <| Tape.pair_prim.comp
    (word_prim.comp fst (succ.comp snd))
    (nat_sub.comp (Box.power_four.comp (succ.comp snd)) (const 1))
  have h : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => Tape.rat (q p.1.1 p.2) < Tape.rat p.1.2) :=
    Tape.rat_lt.comp (hq.comp (fst.comp fst) snd) (snd.comp fst)
  apply (re_exists h).of_eq
  rintro ⟨e,u⟩
  have hl := (tendsto_add_atTop_iff_nat 1).mpr (convergence e)
  simp only [q,Tape.rat_quaternary]
  constructor
  · rintro ⟨t,ht⟩
    have hh : limit e ≤ partialValue e (t+1) :=
      le_of_tendsto hl ((eventually_ge_atTop t).mono (fun _ hi => (strict e).antitone hi))
    exact hh.trans_lt ht
  · intro hu
    exact ((tendsto_order.mp hl).2 _ hu).exists

end
end RankUniversal.Cells
