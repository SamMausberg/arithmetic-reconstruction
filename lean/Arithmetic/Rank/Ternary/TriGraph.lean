import Arithmetic.Rank.Ternary.TriGates
import Mathlib.Tactic.DeriveFintype

/-!
# The three-axis arithmetic graph

There are 25 fixed vertices. Each symbol, including zero and one, has a
master and two readers. Each binary equation has a private row, a private
calibration row and a private column. Among the primary rows and the
equation columns the only forbidden pairs form a matching.
-/
namespace RankGap.Ternary

open Module Transfer Graph922

variable {Γ E R K V W : Type*}

inductive Atom (Γ : Type*)
  | zero
  | one
  | var (i : Γ)
  deriving Fintype,DecidableEq,Repr

def Atom.eval [Ring R] (X : Γ → R) : Atom Γ → R
  | .zero => 0
  | .one => 1
  | .var i => X i

inductive Op
  | add
  | mul
  deriving Fintype,DecidableEq,Repr

structure Gate (Γ : Type*) where
  op : Op
  x : Atom Γ
  y : Atom Γ
  z : Atom Γ
  deriving DecidableEq,Repr

namespace Gate

variable (g : Gate Γ)

def first := match g.op with
  | .add => g.x
  | .mul => g.z

def second := match g.op with
  | .add => g.z
  | .mul => g.x

def calFirst := match g.op with
  | .add => Atom.zero
  | .mul => g.y

def calSecond := match g.op with
  | .add => g.y
  | .mul => Atom.one

/-- The sign is chosen to equal the physical primary row-column product. -/
def residual [Ring R] (X : Γ → R) : R :=
  match g.op with
  | .add => g.x.eval X + g.y.eval X - g.z.eval X
  | .mul => g.z.eval X - g.x.eval X * g.y.eval X

end Gate

abbrev Circuit (Γ E : Type*) := E → Gate Γ

def Sat [Ring R] (D : Circuit Γ E) (X : Γ → R) : Prop := ∀ i, (D i).residual X = 0

def Approx [Field K] [AddCommGroup V] [Module K V]
    (D : Circuit Γ E) (X : Γ → End K V) (n : ℕ) : Prop :=
  ∀ i, rk ((D i).residual X) ≤ n

inductive Node (Γ E : Type*)
  | fixed (l : Slot)
  | master (x : Atom Γ)
  | reader1 (x : Atom Γ)
  | reader2 (x : Atom Γ)
  | primary (i : E)
  | calibrate (i : E)
  | column (i : E)
  deriving Fintype,DecidableEq

open Node Label

abbrev fp (i : Axis) : Node Γ E := fixed (slot (p i))
abbrev fc (i j : Axis) : Node Γ E := fixed (slot (c i j))
abbrev fr (i j : Axis) : Node Γ E := fixed (slot (r i j))

inductive Ban (D : Circuit Γ E) : Node Γ E → Node Γ E → Prop
  | frame (l m : Slot) (h : orth l m = true) : Ban D (.fixed l) (.fixed m)
  | equal12 (x : Atom Γ) : Ban D (fc 1 2) (.master x)
  | equal21 (x : Atom Γ) : Ban D (fc 2 1) (.master x)
  | pinZero : Ban D (fp 1) (.master .zero)
  | pinOne : Ban D (fc 1 0) (.master .one)
  | blank1 (x : Atom Γ) : Ban D (fp 2) (.reader1 x)
  | blank2 (x : Atom Γ) : Ban D (fp 1) (.reader2 x)
  | free1 (x : Atom Γ) : Ban D (fc 2 0) (.reader1 x)
  | free2 (x : Atom Γ) : Ban D (fc 1 0) (.reader2 x)
  | read1 (x : Atom Γ) : Ban D (.master x) (.reader1 x)
  | read2 (x : Atom Γ) : Ban D (.master x) (.reader2 x)
  | main1 (i : E) : Ban D (.primary i) (.reader1 (D i).first)
  | main2 (i : E) : Ban D (.primary i) (.reader2 (D i).second)
  | cal1 (i : E) : Ban D (.calibrate i) (.reader1 (D i).calFirst)
  | cal2 (i : E) : Ban D (.calibrate i) (.reader2 (D i).calSecond)
  | plus (i : E) (h : (D i).op = .add) : Ban D (fr 2 1) (.column i)
  | timesBlank (i : E) (h : (D i).op = .mul) : Ban D (fp 0) (.column i)
  | timesFree (i : E) (h : (D i).op = .mul) : Ban D (fc 0 2) (.column i)
  | calibrate (i : E) : Ban D (.calibrate i) (.column i)
  | check (i : E) : Ban D (.primary i) (.column i)

def graph (D : Circuit Γ E) : SimpleGraph (Node Γ E) where
  Adj x y := x ≠ y ∧ ¬Ban D x y ∧ ¬Ban D y x
  symm := fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩
  loopless := fun _ h => h.1 rfl

theorem Ban.distinct {D : Circuit Γ E} {x y : Node Γ E} (h : Ban D x y) : x ≠ y := by
  cases h
  case frame l m b =>
    intro e
    obtain rfl := Node.fixed.inj e
    have q := (of_decide_eq_true b).1
    rw [Chart.data_diag] at q
    contradiction
  all_goals exact fun e => nomatch e

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def Fitting (D : Circuit Γ E) (v : Node Γ E → Vertex K V W) :=
  ∀ ⦃x y⦄, Ban D x y → (v x).apart (v y)

theorem fits_iff {D : Circuit Γ E} {v : Node Γ E → Vertex K V W} :
    Matches (graph D) v ↔ Fitting D v := by
  classical
  constructor
  · intro h x y b
    exact ⟨h _ _ b.distinct (fun a => a.2.1 b),
      h _ _ (Ne.symm b.distinct) (fun a => a.2.2 b)⟩
  · intro h x y ne n
    by_cases a : Ban D x y
    · exact (h a).1
    by_cases b : Ban D y x
    · exact (h b).2
    exact (n ⟨ne,a,b⟩).elim

end RankGap.Ternary
