import Arithmetic.Rank.Decidability.RankSigmaDelay
import Mathlib.Computability.Primrec
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
Finite register systems with read-only input registers, one output and
one completion indicator. A completed system continues to return the same
answer. All state registers, including the completion bit, start at zero.
-/

namespace RankUniversal
open Rule
noncomputable section
open scoped Classical

structure Box (α : Type) where
  Reg : Type
  [finite : Fintype Reg]
  change : Reg → Rule (α ⊕ Reg)
  answer : Reg
  done : Reg

attribute [instance] Box.finite

namespace Box
variable {α β : Type}

def step (b : Box α) (x : α → ℕ) (s : b.Reg → ℕ) (r : b.Reg) :=
  val 0 (Sum.elim x s) (b.change r)

def trace (b : Box α) (x : α → ℕ) : ℕ → b.Reg → ℕ
  | 0 => fun _ => 0
  | j+1 => b.step x (trace b x j)

def Computes (b : Box α) (f : (α → ℕ) → ℕ) :=
  ∀ x, ∃ n : ℕ, (∀ j < n, b.trace x j b.done = 0) ∧
    ∀ j ≥ n, b.trace x j b.done ≠ 0 ∧ b.trace x j b.answer = f x

def Realizes (f : (α → ℕ) → ℕ) := ∃ b : Box α, b.Computes f

theorem trace_zero (b : Box α) (x : α → ℕ) (i : b.Reg) : b.trace x 0 i = 0 := rfl

theorem trace_succ (b : Box α) (x : α → ℕ) (j : ℕ) :
    b.trace x (j+1) = b.step x (b.trace x j) := rfl

theorem Realizes.of_eq {f g : (α → ℕ) → ℕ} (hf : Realizes f) (h : ∀ x, f x = g x) :
    Realizes g := funext h ▸ hf

def simple (r : Rule α) : Box α where
  Reg := Bool
  change
    | false => rename Sum.inl zero r
    | true => one
  answer := false
  done := true

theorem basic (r : Rule α) : Realizes (fun x => val 0 x r) := by
  refine ⟨simple r,fun x => ⟨1,?_,?_⟩⟩
  · intro j hj
    have : j = 0 := by omega
    rw [this]
    rfl
  · rintro (_|j) hj
    · omega
    · refine ⟨Nat.one_ne_zero,?_⟩
      change val 0 (Sum.elim x ((simple r).trace x j)) (rename Sum.inl zero r) = _
      rw [rename_val]
      rfl

theorem input (i : α) : Realizes (fun x => x i) := basic (copy i)

theorem successor (i : α) : Realizes (fun x => Nat.succ (x i)) := basic (inc i)

theorem blank : Realizes (fun _ : α → ℕ => 0) := basic zero

def all (d : β → α) (r : Rule α) : List β → Rule α
  | [] => r
  | i :: is => branch (d i) zero (all d r is)

theorem all_val (d : β → α) (r : Rule α) (is : List β) (x : α → ℕ) :
    val 0 x (all d r is) = if ∀ i ∈ is, x (d i) ≠ 0 then val 0 x r else 0 := by
  classical
  induction is with
  | nil => simp [all]
  | cons i is ih =>
    rw [all,val,ih]
    by_cases h : x (d i) = 0 <;> simp [h,val]

end Box
end
end RankUniversal
