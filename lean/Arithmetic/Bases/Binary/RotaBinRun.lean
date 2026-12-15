import Arithmetic.Bases.Binary.RotaBinTableDef
import Arithmetic.Bases.Binary.RotaBinMasks

/-!
# Packed compatibility and elimination

A set bit of the forbidden mask records a nonzero marked alternation.
The trace witnesses in a certificate retain every vertex of either
hypothetical frame while progressively shrinking the candidate set.
-/
namespace Rota.Field5.Binary
open Expansion

def maskFor (w : Word) := xorL (sparse w) rectangle

def edges (z : Idx → ℕ) (k : ℕ) : ℕ :=
  match permList[k]? with
  | none => 0
  | some p => xorL (choices z p) maskFor

def forbidden (z : Idx → ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: l => edges z k ||| forbidden z l

def retain (F : ℕ) : List Vertex → ℕ → ℕ
  | [], S => S
  | d :: l, S => retain F l (step F S (observe d))

structure Certificate where
  z : Idx → ℕ
  tests : List ℕ
  witnesses : List Vertex
  last : Vertex

def check (c : Certificate) : Bool :=
  let F := forbidden c.z c.tests
  let S := retain F c.witnesses (2^496-1)
  (S &&& observe c.last) == 0

structure Verified where
  certificates : List Certificate
  sound : certificates.all check = true

end Rota.Field5.Binary
