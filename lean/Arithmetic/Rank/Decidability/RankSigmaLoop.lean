import Arithmetic.Rank.Decidability.RankSigmaComposition
import Mathlib.Tactic.DeriveFintype

/-!
Bounded iteration of a box. The input consists of a count, an initial
value and a list of parameters. Each call of the inner box sees the
iteration number, the current value and the original parameters.
-/
namespace RankUniversal.Box
open Rule
noncomputable section

variable {α : Type}

abbrev Args (α : Type) := Option (Option α)

def params (x : Args α → ℕ) (i : α) := x (some (some i))

def args (t a : ℕ) (x : α → ℕ) : Args α → ℕ
  | none => t
  | some none => a
  | some (some i) => x i

@[simp] theorem params_args (t a : ℕ) (x : α → ℕ) : params (args t a x) = x := rfl

def recurse (g : (Args α → ℕ) → ℕ) (x : Args α → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (x (some none)) (fun i a => g (args i a (params x))) n

@[simp] theorem recurse_succ (g : (Args α → ℕ) → ℕ) (x : Args α → ℕ) (n : ℕ) :
    recurse g x (n+1) = g (args n (recurse g x n) (params x)) := rfl

def iterated (g : (Args α → ℕ) → ℕ) (x : Args α → ℕ) := recurse g x (x none)

inductive Control where
  | init | left | index | acc | stop
  deriving DecidableEq, Fintype

namespace Loop
open Control
variable (b : Box (Args α))

abbrev State := Control ⊕ b.Reg
abbrev Input := Args α ⊕ State b

def c (v : Control) : Input b := Sum.inr (Sum.inl v)
def child (r : b.Reg) : Input b := Sum.inr (Sum.inr r)

def place : Args α ⊕ b.Reg → Input b
  | .inl none => c b index
  | .inl (some none) => c b acc
  | .inl (some (some i)) => Sum.inl (some (some i))
  | .inr r => child b r

def update (seed : Rule (Input b)) (r : Control) (next : Rule (Input b)) :
    Rule (Input b) :=
  branch (c b init) seed (branch (c b left) (copy (c b r))
    (branch (child b b.done) (copy (c b r)) next))

def change : State b → Rule (Input b)
  | .inl .init => one
  | .inl .left => update b (copy (.inl none)) left (dec (c b left))
  | .inl .index => update b zero index (inc (c b index))
  | .inl .acc => update b (copy (.inl (some none))) acc (copy (child b b.answer))
  | .inl .stop => branch (c b init) zero (branch (c b left) one zero)
  | .inr r => branch (c b init) zero (branch (c b left) zero
      (branch (child b b.done) (rename (place b) zero (b.change r)) zero))

def loop : Box (Args α) where
  Reg := State b
  change := change b
  answer := Sum.inl acc
  done := Sum.inl stop

def state (n i a d : ℕ) (s : b.Reg → ℕ) : State b → ℕ
  | .inl .init => 1
  | .inl .left => n
  | .inl .index => i
  | .inl .acc => a
  | .inl .stop => d
  | .inr r => s r

variable (x : Args α → ℕ)

theorem seed :
    (loop b).trace x 1 = state b (x none) 0 (x (some none)) 0 0 := by
  funext v
  change val 0 (Sum.elim x (fun _ => 0)) (change b v) = _
  rcases v with (_|_|_|_|_)|r <;> rfl

theorem finish (i a d : ℕ) :
    (loop b).step x (state b 0 i a d 0) = state b 0 i a 1 0 := by
  funext v
  change val 0 (Sum.elim x (state b 0 i a d 0)) (change b v) = _
  rcases v with (_|_|_|_|_)|r <;> rfl

theorem feed (n i a : ℕ) (s : b.Reg → ℕ) :
    Sum.elim x (state b n i a 0 s) ∘ place b = Sum.elim (args i a (params x)) s := by
  funext v
  rcases v with (_|(_|j))|r <;> rfl

theorem work (n i a : ℕ) (s : b.Reg → ℕ) (hs : s b.done = 0) :
    (loop b).step x (state b (n+1) i a 0 s) =
      state b (n+1) i a 0 (b.step (args i a (params x)) s) := by
  funext v
  change val 0 (Sum.elim x (state b (n+1) i a 0 s)) (change b v) = _
  rcases v with r|r
  · cases r <;> simp [change,update,val,c,child,state,hs]
  · simp only [change,val,one_ne_zero,c,child,Sum.elim_inr,state,Nat.succ_ne_zero,if_false,hs,
      if_true,rename_val]
    rw [feed]
    rfl

theorem reset (n i a : ℕ) (s : b.Reg → ℕ) (hs : s b.done ≠ 0) :
    (loop b).step x (state b (n+1) i a 0 s) = state b n (i+1) (s b.answer) 0 0 := by
  funext v
  change val 0 (Sum.elim x (state b (n+1) i a 0 s)) (change b v) = _
  rcases v with (_|_|_|_|_)|r <;> simp [change,update,val,c,child,state,hs]

end Loop
end
end RankUniversal.Box
