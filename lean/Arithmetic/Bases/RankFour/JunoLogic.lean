import Arithmetic.Bases.RankFour.JunoResolution

/-! Propositional atoms and the clauses of the rank-three bridge. -/
namespace Rota.Juno.Logic
open Rota.Resolution

abbrev Vals := Nat → Prop

def cell (r i : Nat) : Nat := 3 * (r % 3) + (i % 3)

def l (a : Nat) : Nat := 1 + a % 9

def qRaw (a b : Nat) : Nat := 10 + 9 * (a % 9) + b % 9

def pRaw (j a b : Nat) : Nat := 91 + 81 * (j % 3) + 9 * (a % 9) + b % 9

def hRaw (j a b c : Nat) : Nat :=
  334 + 729 * (j % 3) + 81 * (a % 9) + 9 * (b % 9) + c % 9

def q (a b : Nat) : Nat := if a ≤ b then qRaw a b else qRaw b a

def p (j a b : Nat) : Nat := if a ≤ b then pRaw j a b else pRaw j b a

def h (j a b c : Nat) : Nat :=
  if a ≤ b then
    if b ≤ c then hRaw j a b c
    else if a ≤ c then hRaw j a c b else hRaw j c a b
  else
    if a ≤ c then hRaw j b a c
    else if b ≤ c then hRaw j b c a else hRaw j c b a

/-- Six possible orders, coded by a cyclic offset and a choice of sign. -/
def turn (k i : Nat) : Nat :=
  if k % 6 < 3 then (k + i) % 3 else (k + 2*i) % 3

def col (i u v w : Nat) : Nat :=
  h i (cell 0 (turn u i)) (cell 1 (turn v i)) (cell 2 (turn w i))

def own (j i : Nat) : Nat := h j (cell i 0) (cell i 1) (cell i 2)

def row (r a b : Nat) : Nat := q (cell r a) (cell r b)

def good (r : Nat) : Nat := row r 0 2

/-- The rank facts hold for all natural indices, with row and entry numbers
read cyclically. No SAT-generated assumptions are needed. -/
structure Facts (f : Vals) : Prop where
  live : ∀ a b, f (q a b) → f (l a)
  apart : ∀ a b c, f (q a b) → f (l c) → f (q a c) ∨ f (q b c)
  basis : ∀ i, f (own i i)
  lift : ∀ i a b, f (q a b) → f (p i a b)
  proj : ∀ i a b c, f (h i a b c) → f (q a b) ∨ f (q a c) ∨ f (q b c)
  pair : ∀ i a b c, f (h i a b c) → f (p i a b)
  link : ∀ i a b c, f (p i a b) → f (q a c) → f (q a b) ∨ f (h i a b c)
  plane : ∀ i a b c d, f (p i a b) → f (h i a c d) → f (h i a b c) ∨ f (h i a b d)
  block : ∀ u v w, f (col 0 u v w) → f (col 1 u v w) → f (col 2 u v w) → False

/-- The first two entries are distinct nonloop classes. If the last entry
gives a third class, then it differs from each of the first two. -/
structure Normal (f : Vals) : Prop where
  start : ∀ r, f (row r 0 1)
  order : ∀ r, f (good r) → f (row r 1 2)
  first : ∀ r i j, f (good (1 + r % 2)) →
    f (q (cell 0 (i % 2)) (cell (1 + r % 2) (i % 2 + 1 + j % 2)))
  last : ∀ r j, f (good 0) → f (good (1 + r % 2)) →
    f (q (cell 0 2) (cell (1 + r % 2) (j % 2)))

def Aligned (f : Vals) : Prop :=
  ∀ r j, ¬ f (q (cell 0 j) (cell (1 + r % 2) j))

def AllGood (f : Vals) : Prop := ∀ r, f (good r)

variable {f : Vals}

/- The four recurring clause shapes. -/
theorem np {a b : Nat} (hh : f a → f b) : Clause f (bit b) (bit a) :=
  fun hp hn ↦ hp b (by simp) (hh (hn a (by simp)))

theorem nnpp {a b c d : Nat} (hh : f a → f b → f c ∨ f d) :
    Clause f (bit c ||| bit d) (bit a ||| bit b) := by
  intro hp hn
  rcases hh (hn a (by simp)) (hn b (by simp)) with h|h
  · exact hp c (by simp) h
  · exact hp d (by simp) h

theorem nppp {a b c d : Nat} (hh : f a → f b ∨ f c ∨ f d) :
    Clause f (bit b ||| bit c ||| bit d) (bit a) := by
  intro hp hn
  rcases hh (hn a (by simp)) with h|h|h
  · exact hp b (by simp) h
  · exact hp c (by simp) h
  · exact hp d (by simp) h

theorem nnn {a b c : Nat} (hh : f a → f b → f c → False) :
    Clause f 0 (bit a ||| bit b ||| bit c) :=
  fun _ hn ↦ hh (hn a (by simp)) (hn b (by simp)) (hn c (by simp))

theorem nnp {a b c : Nat} (hh : f a → f b → f c) :
    Clause f (bit c) (bit a ||| bit b) :=
  fun hp hn ↦ hp c (by simp) (hh (hn a (by simp)) (hn b (by simp)))

namespace Facts
variable (t : Facts f)
include t

theorem c0 (a b : Nat) : Clause f (bit (l a)) (bit (q a b)) := np (t.live a b)
theorem c1 (a b c : Nat) :
    Clause f (bit (q a c) ||| bit (q b c)) (bit (q a b) ||| bit (l c)) :=
  nnpp (t.apart a b c)
theorem c2 (i : Nat) : Clause f (bit (own i i)) 0 := single (t.basis i)
theorem c3 (i a b : Nat) : Clause f (bit (p i a b)) (bit (q a b)) := np (t.lift i a b)
theorem c4 (i a b c : Nat) :
    Clause f (bit (q a b) ||| bit (q a c) ||| bit (q b c)) (bit (h i a b c)) :=
  nppp (t.proj i a b c)
theorem c5 (i a b c : Nat) :
    Clause f (bit (p i a b)) (bit (h i a b c)) := np (t.pair i a b c)
theorem c6 (i a b c : Nat) :
    Clause f (bit (q a b) ||| bit (h i a b c)) (bit (p i a b) ||| bit (q a c)) :=
  nnpp (t.link i a b c)
theorem c7 (i a b c d : Nat) :
    Clause f (bit (h i a b c) ||| bit (h i a b d)) (bit (p i a b) ||| bit (h i a c d)) :=
  nnpp (t.plane i a b c d)
theorem c8 (u v w : Nat) :
    Clause f 0 (bit (col 0 u v w) ||| bit (col 1 u v w) ||| bit (col 2 u v w)) :=
  nnn (t.block u v w)
end Facts

namespace Normal
variable (t : Normal f)
include t
theorem c9 (r : Nat) : Clause f (bit (row r 0 1)) 0 := single (t.start r)
theorem c10 (r : Nat) : Clause f (bit (row r 1 2)) (bit (good r)) := np (t.order r)
theorem c11 (r i j : Nat) :
    Clause f (bit (q (cell 0 (i % 2)) (cell (1 + r % 2) (i % 2 + 1 + j % 2))))
        (bit (good (1 + r % 2))) := np (t.first r i j)
theorem c12 (r j : Nat) :
    Clause f (bit (q (cell 0 2) (cell (1 + r % 2) (j % 2))))
        (bit (good 0) ||| bit (good (1 + r % 2))) := nnp (t.last r j)
end Normal

theorem c13 (g : AllGood f) (r : Nat) : Clause f (bit (good r)) 0 := single (g r)
theorem c14 (h : Aligned f) (r j : Nat) :
    Clause f 0 (bit (q (cell 0 j) (cell (1 + r % 2) j))) := neg (h r j)

end Rota.Juno.Logic
