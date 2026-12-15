import Arithmetic.Rank.Decidability.RankGraphCode
import Arithmetic.Rank.Circuits.GateData
import Arithmetic.Rank.Profiles.NCCompileRank

/-!
Evaluate a postfix word in a finite-list algebra that records the
subexpression names, weights and signed arithmetic constraints.
Duplicate subexpressions receive the same name. No search for a
finite-dimensional representation enters into this computation.
-/
namespace RankUniversal.Graphs.Front
open Postfix NCPoly
noncomputable section
open scoped Classical

abbrev Named := ℕ × List GateTerm
abbrev Report := ℕ × ℕ × List Named

def input (i : ℕ) := Nat.pair 0 i
def wireName (p : ℕ) := Nat.pair 1 p
def lhs (i j : ℕ) := Nat.pair 2 (Nat.pair i j)
def rhs (i j : ℕ) := Nat.pair 3 (Nat.pair i j)
def mid (i j : ℕ) := Nat.pair 4 (Nat.pair i j)
def out (i : ℕ) := Nat.pair 5 i

def self (p : ℕ) : GateTerm := (false,some (wireName p),none)

def record (p w : ℕ) (v : List GateTerm) (l : List Named) : Report :=
  (p,w,(wireName p,self p :: v) :: l)

def varReport (i : ℕ) := record (Nat.pair 0 i) 1 [(true,some (input i),none)] []
def natReport (r : ℕ) := record (Nat.pair 1 r) 1 (List.replicate r (true,none,none)) []
def negReport (a : Report) :=
  record (Nat.pair 2 a.1) (a.2.1+1) [(false,some (wireName a.1),none)] a.2.2
def addReport (a b : Report) :=
  record (Nat.pair 3 (Nat.pair a.1 b.1)) (a.2.1+b.2.1+1)
    [(true,some (wireName a.1),none),(true,some (wireName b.1),none)] (a.2.2 ++ b.2.2)
def mulReport (a b : Report) :=
  record (Nat.pair 4 (Nat.pair a.1 b.1)) (a.2.1+b.2.1+1)
    [(true,some (wireName a.1),some (wireName b.1))] (a.2.2 ++ b.2.2)

def reportOps (cap : ℕ) : Ops Report where
  var i := varReport (min i cap)
  lit := natReport
  neg := negReport
  add := addReport
  mul := mulReport

variable {n : ℕ}

def key : Expr (Fin n) → ℕ
  | .var i => Nat.pair 0 i.val
  | .nat r => Nat.pair 1 r
  | .neg a => Nat.pair 2 (key a)
  | .add a b => Nat.pair 3 (Nat.pair (key a) (key b))
  | .mul a b => Nat.pair 4 (Nat.pair (key a) (key b))

theorem key_injective : Function.Injective (key (n := n)) := by
  intro p q h
  induction p generalizing q <;> cases q <;> simp [key,Nat.pair_eq_pair] at h ⊢
  · exact Fin.ext h
  · exact h
  · rename_i _ ha _
    exact ha h
  · rename_i a b ha hb x y
    exact ⟨ha h.1,hb h.2⟩
  · rename_i a b ha hb x y
    exact ⟨ha h.1,hb h.2⟩

def arith (p : Expr (Fin n)) : Named :=
  (wireName (key p), self (key p) ::
    match p with
    | .var i => [(true,some (input i.val),none)]
    | .nat r => List.replicate r (true,none,none)
    | .neg a => [(false,some (wireName (key a)),none)]
    | .add a b => [(true,some (wireName (key a)),none),(true,some (wireName (key b)),none)]
    | .mul a b => [(true,some (wireName (key a)),some (wireName (key b)))])

def visit : Expr (Fin n) → List Named
  | .var i => [arith (.var i)]
  | .nat r => [arith (.nat r : Expr (Fin n))]
  | .neg a => arith (.neg a) :: visit a
  | .add a b => arith (.add a b) :: (visit a ++ visit b)
  | .mul a b => arith (.mul a b) :: (visit a ++ visit b)

theorem visit_iff (p : Expr (Fin n)) (z : Named) :
    z ∈ visit p ↔ ∃ q ∈ parts p, arith q = z := by
  induction p <;> simp [visit,parts, *,eq_comm] <;> grind

def report (p : Expr (Fin n)) : Report := (key p, weight p, visit p)

theorem hom (cap : ℕ) : (syntaxOps cap).Hom (reportOps cap) report :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def entry (s : Instance) (i j : ℕ) := (reportOps s.1).run (word s i j)

theorem entry_eq (s : Instance) (i : Fin s.2.1) (j : Fin s.2.2.1) :
    entry s i j = report (matrix s i j) :=
  ((hom s.1).run_map (word s i j)).symm

end
end RankUniversal.Graphs.Front
