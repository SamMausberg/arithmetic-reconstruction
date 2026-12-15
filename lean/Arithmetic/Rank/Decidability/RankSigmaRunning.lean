import Arithmetic.Rank.Decidability.RankSigmaFamily

/-!
Effective finite-prefix evaluation on the parameterized family.
A fixed box can be simulated by primitive recursion on a fixed-length
vector. The extra chain of length e+1 just delays the trace.
-/
namespace RankUniversal
open Primrec
noncomputable section

theorem Rule.val_prim {α ι : Type*} [Primcodable α] {time : α → ℕ} {x : α → ι → ℕ}
    (ht : Primrec time) (hx : ∀ i, Primrec (fun z => x z i)) (r : Rule ι) :
    Primrec (fun z => Rule.val (time z) (x z) r) := by
  induction r with
  | zero => exact const 0
  | one => exact const 1
  | time => exact ht
  | copy i => exact hx i
  | inc i => exact nat_add.comp (hx i) (const 1)
  | dec i => exact nat_sub.comp (hx i) (const 1)
  | branch i y n hy hn => exact Primrec.ite (Primrec.eq.comp (hx i) (const 0)) hy hn

theorem fin_assemble {α : Type*} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (h : ∀ i, Primrec (fun a => f a i)) : Primrec f := by
  have hf : Primrec₂ (fun i a => f a i) := fin_curry₁.mpr h
  exact fin_curry.mpr hf.swap

namespace Box
variable (b : Box Unit)

def numbering := Fintype.equivFin b.Reg
abbrev States := Fin (Fintype.card b.Reg) → ℕ

def up (e : ℕ) (p : ℕ × b.States) (i : Fin (Fintype.card b.Reg)) : ℕ :=
  b.step (fun _ => e) (p.2 ∘ b.numbering) (b.numbering.symm i)

theorem up_prim : Primrec₂ b.up := by
  apply Primrec₂.mk
  apply fin_assemble
  intro i
  apply Rule.val_prim (const 0)
  intro u
  cases u with
  | inl _ => exact fst
  | inr r => exact fin_app.comp (snd.comp snd) (const (b.numbering r))

def state (e t : ℕ) : b.States := b.trace (fun _ => e) t ∘ b.numbering.symm

theorem state_prim : Primrec₂ b.state := by
  apply (nat_rec (const (0 : b.States)) b.up_prim).of_eq
  intro e j
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only; rw [ih]
    funext i
    have he : b.state e j ∘ b.numbering = b.trace (fun _ => e) j := by
      funext r
      simp [state]
    rw [up,he]
    rfl

theorem computed (r : b.Reg) : Primrec₂ (fun e j => b.trace (fun _ => e) j r) :=
  (fin_app.comp (b.state_prim.comp fst snd) (const (b.numbering r))).to₂.of_eq
    (fun e j => by simp [state])

theorem delay (e j : ℕ) (r : b.Reg) :
    (b.closed e).run j (cell b e r) = b.trace (fun _ => e) (j-(e+1)) r := by
  by_cases h : e+1 ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    exact congrFun (b.closed_trace e k) r
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    cases j with
    | zero => rfl
    | succ j =>
      change Rule.val j ((b.closed e).run j) (b.load e (.inr (some r))) = 0
      rw [load,Rule.val,b.chain_ready,if_neg (show ¬ e < j by omega),if_pos rfl,Rule.val]

theorem closed_emit_prim : Primrec₂ (fun e j => (b.closed e).emit j) := by
  have ht : Primrec (fun z : ℕ × ℕ => (b.closed z.1).run z.2 (cell b z.1 b.answer)) := by
    simp only [delay]
    exact (b.computed b.answer).comp fst (nat_sub.comp snd (nat_add.comp fst (const 1)))
  have hx := Primrec.eq.comp ht (const 0)
  exact (Primrec.ite (hx.and hx) (const 1) (const 0)).to₂

end Box

namespace Factorial

def next (j : ℕ) (p : ℕ × ℕ) :=
  if p.1 = 0 then ((j+1)*p.2-1,p.2+1) else (p.1-1,p.2)

theorem next_prim : Primrec₂ next :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0))
    ((nat_sub.comp (nat_mul.comp (nat_add.comp fst (const 1)) (snd.comp snd)) (const 1)).pair
      (nat_add.comp (snd.comp snd) (const 1)))
    ((nat_sub.comp (fst.comp snd) (const 1)).pair (snd.comp snd)))

theorem tick_prim : Primrec RankClock.tick := by
  apply (nat_rec₁ (0,1) next_prim).of_eq
  intro j
  induction j with
  | zero => rfl
  | succ j ih => dsimp only; rw [ih]; rfl

theorem emit_prim : Primrec RankClock.emit :=
  Primrec.ite (Primrec.eq.comp (fst.comp tick_prim) (const 0)) (const 1) (const 0)

theorem count_prim : Primrec count := by
  have h : Primrec₂ (fun j a => a+RankClock.emit j) :=
    Primrec₂.mk (nat_add.comp snd (emit_prim.comp fst))
  apply (nat_rec₁ 0 h).of_eq
  intro j
  induction j with
  | zero => rfl
  | succ j ih => dsimp only; rw [ih]; rfl

end Factorial

theorem Box.emit_prim (b : Box Unit) : Primrec₂ (fun e j => (b.closed e).slow.emit j) := by
  have h : Primrec₂ (fun e j =>
      RankClock.emit j * (b.closed e).emit (Factorial.count j)) :=
    Primrec₂.mk (nat_mul.comp (Factorial.emit_prim.comp snd)
      (b.closed_emit_prim.comp fst (Factorial.count_prim.comp snd)))
  apply (nat_casesOn' (const 1) h).of_eq
  intro e j
  cases j with
  | zero => rfl
  | succ j => exact ((b.closed e).slow_emit j).symm

end
end RankUniversal
