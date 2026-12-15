import Arithmetic.Rank.Ternary.TriCodePrim
import Arithmetic.Rank.Decidability.RankGraphTree

/-!
# Reading postfix syntax directly into a binary gate list

Each intermediate value carries the name of its subexpression and the
list of binary equations defining its value, in the same order as
Arithmetic.rules. Repeated substrings reuse the same wire name.
-/
namespace RankUniversal.Graphs.Three
open NCPoly Postfix RankGap.Ternary RankGap.Graph922

abbrev Script := ℕ × List Code

def switchId : Option Switch.Var → ℕ
  | none => Nat.pair 1 0
  | some v => Nat.pair 1 ((enum Switch.Var).idxOf v + 1)

def wire (p : ℕ) := variableId (Nat.pair 0 p)

def litWire (r : ℕ) := wire (Nat.pair 1 r)

def next (r : ℕ) (xs : List Code) : List Code :=
  (false,litWire r,1,litWire (r+1)) :: xs

def lits (r : ℕ) : List Code :=
  Nat.rec [(false,0,0,litWire 0)] next r

def input (i : ℕ) : Script := (Nat.pair 0 i,[])

def numeral (r : ℕ) : Script := (Nat.pair 1 r,lits r)

def negative (x : Script) : Script :=
  let p := Nat.pair 2 x.1
  (p,(false,wire x.1,wire p,0) :: x.2)

def binary (b : Bool) (x y : Script) : Script :=
  let p := Nat.pair (if b then 4 else 3) (Nat.pair x.1 y.1)
  (p,(b,wire x.1,wire y.1,wire p) :: (x.2 ++ y.2))

def ops (cap : ℕ) : Ops Script where
  var i := input (min i cap)
  lit := numeral
  neg := negative
  add := binary false
  mul := binary true

def read (s : Instance) (ij : ℕ × ℕ) := (ops s.1).run (word s ij.1 ij.2)

variable {n : ℕ}

def token : Arithmetic.Token (Fin n) → ℕ :=
  Sum.elim (fun e => Nat.pair 0 (Front.key e)) switchId

theorem switch_inj : Function.Injective switchId := by
  rintro (_|a) (_|b) <;> simp [switchId,Nat.pair_eq_pair]
  exact (List.idxOf_inj (in_enum _) (in_enum _)).mp

theorem token_inj : Function.Injective (token (n := n)) := by
  rintro (x|a) (y|b)
  · simp [token,Nat.pair_eq_pair,Front.key_injective.eq_iff]
  · cases b <;> simp [token,switchId,Nat.pair_eq_pair]
  · cases a <;> simp [token,switchId,Nat.pair_eq_pair]
  · simp [token,switch_inj.eq_iff]

def script (e : Expr (Fin n)) : Script :=
  (Front.key e,(Arithmetic.rules e).map (code token))

theorem lits_eq (r : ℕ) :
    (Arithmetic.literal (Γ := Fin n) r).map (code token) = lits r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Arithmetic.literal,List.map_cons,ih]
    rfl

theorem hom (cap : ℕ) : (syntaxOps cap).Hom (ops cap) script := by
  constructor
  · intro i; rfl
  · intro r
    change (_, (Arithmetic.literal (Γ := Fin (cap+1)) r).map (code token)) = _
    rw [lits_eq]
    rfl
  · intro x; rfl
  · intro x y
    change script (.add x y) = binary false (script x) (script y)
    simp only [script,Arithmetic.rules,List.map_cons,List.map_append]
    rfl
  · intro x y
    change script (.mul x y) = binary true (script x) (script y)
    simp only [script,Arithmetic.rules,List.map_cons,List.map_append]
    rfl

theorem read_eq (s : Instance) (i : Fin s.2.1) (j : Fin s.2.2.1) :
    read s (i,j) = script (matrix s i j) :=
  ((hom s.1).run_map _).symm

end RankUniversal.Graphs.Three
