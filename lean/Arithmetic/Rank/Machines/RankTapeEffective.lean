import Arithmetic.Rank.Machines.RankTapeDigits

/-!
The sampling clock is primitive recursive in the characteristic. The
indices can be read directly from two ordinary machine registers.
-/
namespace RankUniversal.Tape
open Primrec
noncomputable section

theorem run_primitive {ι : Type} [Fintype ι] (p : Machine ι) (r : ι) :
    Primrec (fun t => p.run t r) := by
  let e := Fintype.equivFin ι
  let V := Fin (Fintype.card ι) → ℕ
  let f (t : ℕ) (x : V) (i : Fin (Fintype.card ι)) :=
    Rule.val t (x ∘ e) (p.update (e.symm i))
  have hf : Primrec₂ f := by
    apply Primrec₂.mk
    apply fin_assemble
    intro i
    apply Rule.val_prim fst
    intro k
    exact fin_app.comp snd (const (e k))
  have hv : Primrec (fun t => p.run t ∘ e.symm) := by
    apply (nat_rec₁ (0 : V) hf).of_eq
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only
      rw [ih]
      funext i
      have he : (p.run t ∘ e.symm) ∘ e = p.run t := by funext u; simp
      unfold f
      rw [he]
      rfl
  exact (fin_app.comp hv (const (e r))).of_eq (fun _ => by simp)

namespace Printer
open Control
variable {b : Box (Fin 2)} {a : ℕ → ℕ}

def printed (b : Box (Fin 2)) (t : ℕ) :=
  run b t (c b stage) - run b t (c b publish)

theorem printed_step (b : Box (Fin 2)) (t : ℕ) :
    printed b (t+1) = run b t (c b stage) := by
  change Rule.val t (run b t) (change b (.inl stage)) -
    Rule.val t (run b t) (change b (.inl publish)) = _
  simp only [change,Rule.val]
  split_ifs <;> omega

theorem printed_mono (b : Box (Fin 2)) : Monotone (printed b) :=
  monotone_nat_of_le_succ fun t => by rw [printed_step]; exact Nat.sub_le _ _

variable (hb : Calculates b (digit a))

theorem printed_eq (t : ℕ) : printed b t = latest hb t := by
  let n := latest hb t
  have h₀ : printed b (clock hb n) = n := by
    rw [printed,show run b (clock hb n) = clean b n 0 n from (times hb n).2.clock]
    rfl
  have h₁ : printed b (clock hb (n+1)-1) = n := by
    rw [printed,clock_full]
    rfl
  obtain ⟨hl,hr⟩ := between hb t
  exact le_antisymm ((printed_mono b (Nat.le_sub_one_of_lt hr)).trans_eq h₁)
    (h₀.symm.trans_le (printed_mono b hl))

theorem index_prim : Primrec (index hb) := by
  have h : Primrec (printed b) := nat_sub.comp
    (run_primitive (machine b) (c b stage)) (run_primitive (machine b) (c b publish))
  exact (h.comp (nat_sub.comp Primrec.id (const 1))).of_eq (fun m => printed_eq hb (m-1))

end Printer
end
end RankUniversal.Tape
