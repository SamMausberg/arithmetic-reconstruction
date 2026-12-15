import Arithmetic.Bases.Prefix.DeltaPartition
import Arithmetic.Bases.RankFour.JunoResolution

/-! Four two-dimensional quotients in complementary pairs. -/
open Set
noncomputable section
namespace Rota.FourSlots
open Delta Resolution

variable {α : Type*}

/-- The two sums dominate the original rank, and each slot is a quotient. -/
structure Compatible (R : Rank α) (Q : Fin 4 → Rank α) : Prop where
  small : ∀ j S, Q j S ≤ 2
  first : ∀ S, R S ≤ Q 0 S + Q 1 S
  second : ∀ S, R S ≤ Q 2 S + Q 3 S
  inc : ∀ j S x, Q j (insert x S) + R S ≤ Q j S + R (insert x S)

/-- Assignments of the two remaining rows. -/
def Solves (Q : Fin 4 → Rank α) (X Y : Set α) : Prop :=
  ∃ f g : Fin 4 → α, range f = X ∧ range g = Y ∧ ∀ j, Q j {f j, g j} = 2

inductive Shape where
  | same
  | opposite
  | crossed

open Shape

/-- The first slot pair uses positions 01 and 23. The second pair can then
    be put in one of the following three forms by relabelling within 01,23. -/
def Mark (Q : Fin 4 → Rank α) (x : Fin 4 → α) (s : Shape) : Prop :=
  Q 0 {x 0,x 1} = 2 ∧ Q 1 {x 2,x 3} = 2 ∧
  match s with
  | same => Q 2 {x 0,x 1} = 2 ∧ Q 3 {x 2,x 3} = 2
  | opposite => Q 2 {x 2,x 3} = 2 ∧ Q 3 {x 0,x 1} = 2
  | Shape.crossed => Q 2 {x 0,x 2} = 2 ∧ Q 3 {x 1,x 3} = 2

structure Table (α : Type*) where
  R : Rank α
  Q : Fin 4 → Rank α
  ok : Compatible R Q
  x : Fin 4 → α
  y : Fin 4 → α
  bx : R.Base (range x)
  byy : R.Base (range y)
  ix : Function.Injective x
  iy : Function.Injective y

def f4 (i : ℕ) : Fin 4 := ⟨i % 4, by omega⟩
def pos (r i : ℕ) : ℕ := 4 * (r % 2) + i % 4

namespace Table

variable (T : Table α)
def entry (i : ℕ) := if i % 8 < 4 then T.x (f4 i) else T.y (f4 i)

def row (r : ℕ) : Fin 4 → α := if r % 2 = 0 then T.x else T.y

lemma rowInj (r : ℕ) : Function.Injective (T.row r) := by
  unfold row
  split <;> first | exact T.ix | exact T.iy

lemma rowBase (r : ℕ) : T.R.Base (range (T.row r)) := by
  unfold row
  split <;> first | exact T.bx | exact T.byy

lemma at_pos (r i : ℕ) : T.entry (pos r i) = T.row r (f4 i) := by
  have hp : f4 (pos r i) = f4 i := by ext; simp [f4,pos]
  unfold entry row
  rw [hp]
  split_ifs <;> first | rfl | unfold pos at *; omega

lemma entry_mod (i : ℕ) : T.entry (i % 8) = T.entry i := by
  have hp : f4 (i % 8) = f4 i := by ext; simp [f4]
  unfold entry
  rw [Nat.mod_mod, hp]

end Table
end Rota.FourSlots
