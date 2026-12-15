import Arithmetic.Rank.Circuits.TransferPacking
import Arithmetic.Rank.Circuits.TransferRank

/-!
The oriented frame graph. Each data coordinate is named some i and the
auxiliary coordinate is none. Extra isolated constructor values keep the
indexing independent of a choice of enumeration of the data axes.
-/

namespace RankGap.Transfer

open Graph922 Module

inductive RigNode (I : Type*)
  | anchor (i : Option I)
  | R (i j : Option I)
  | C (i j : Option I)
  | other (i j : I) (b : Body)
  deriving DecidableEq

def rigEquiv (I : Type*) :
    (Option I ⊕ (Option I × Option I) ⊕ (Option I × Option I) ⊕ (I × I × Body)) ≃
      RigNode I where
  toFun := Sum.elim RigNode.anchor (Sum.elim (fun p => .R p.1 p.2)
    (Sum.elim (fun p => .C p.1 p.2) (fun p => .other p.1 p.2.1 p.2.2)))
  invFun
    | .anchor i => .inl i
    | .R i j => .inr (.inl (i,j))
    | .C i j => .inr (.inr (.inl (i,j)))
    | .other i j b => .inr (.inr (.inr (i,j,b)))
  left_inv := by rintro (x|x|x|x) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance {I : Type*} [Fintype I] : Fintype (RigNode I) := Fintype.ofEquiv _ (rigEquiv I)

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def atAxis (i j : I) : Axis → Option I := ![some i,some j,none]

def rigSlot (i j : I) : Slot → RigNode I
  | .inl a => .anchor (atAxis i j a)
  | .inr .r12 => .R (some i) (some j)
  | .inr .r13 => .R (some i) none
  | .inr .r21 => .R (some j) (some i)
  | .inr .r23 => .R (some j) none
  | .inr .r31 => .R none (some i)
  | .inr .r32 => .R none (some j)
  | .inr .c12 => .C (some i) (some j)
  | .inr .c13 => .C (some i) none
  | .inr .c21 => .C (some j) (some i)
  | .inr .c23 => .C (some j) none
  | .inr .c31 => .C none (some i)
  | .inr .c32 => .C none (some j)
  | .inr b => .other i j b

inductive RigBan : RigNode I → RigNode I → Prop
  | anchor (i j : Option I) (ne : i ≠ j) : RigBan (.anchor i) (.anchor j)
  | inside (i j : I) (ne : i ≠ j) (a b : Slot) (h : orth a b = true) :
      RigBan (rigSlot i j a) (rigSlot i j b)
  | outside (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : Slot) :
      RigBan (rigSlot i j a) (.anchor (some k))

def rigGraph (I : Type*) : SimpleGraph (RigNode I) where
  Adj x y := x ≠ y ∧ ¬RigBan x y ∧ ¬RigBan y x
  symm := fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩
  loopless := fun _ h => h.1 rfl

structure SlotFit (I K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  v : RigNode I → Vertex K V W
  fit : Matches (rigGraph I) v

namespace SlotFit

def anchor (F : SlotFit I K V W) (i : Option I) := F.v (.anchor i)
def R (F : SlotFit I K V W) (i j : Option I) := F.v (.R i j)
def C (F : SlotFit I K V W) (i j : Option I) := F.v (.C i j)

theorem off (F : SlotFit I K V W) (i j : Option I) (ij : i ≠ j) :
    (F.anchor i).forbids (F.anchor j) :=
  F.fit _ _ (fun e => ij (RigNode.anchor.inj e)) (fun h => h.2.1 (.anchor i j ij))

end SlotFit

def modelR (axis : Option I → Vertex K V W) (p : End K V) (i j : I) : End K W :=
  (axis (some i)).P +
    ((axis (some i)).Q ∘ₗ p ∘ₗ (axis (some j)).L) +
    ((axis (some j)).Q ∘ₗ (1 - p) ∘ₗ (axis (some i)).L)

def modelC (axis : Option I → Vertex K V W) (p : End K V) (i j : I) : End K W :=
  (axis (some i)).P -
    ((axis (some j)).Q ∘ₗ p ∘ₗ (axis (some i)).L) -
    ((axis (some i)).Q ∘ₗ (1 - p) ∘ₗ (axis (some j)).L)

/-- A uniform bound, deliberately rounded upward. -/
def orientationCost : ℕ := 100000000

structure Oriented (F : SlotFit I K V W) (d : ℕ) where
  axis : Option I → Vertex K V W
  agree : ∀ i, (axis i).P = (F.anchor i).P
  off : ∀ i j, i ≠ j → (axis i).forbids (axis j)
  p : End K V
  pid : p * p = p
  Rnear : ∀ i j, i ≠ j →
    Near (F.R (some i) (some j)).P (modelR axis p i j) (orientationCost * d)
  Cnear : ∀ i j, i ≠ j →
    Near (F.C (some i) (some j)).P (modelC axis p i j) (orientationCost * d)

namespace Oriented

variable {F : SlotFit I K V W} {d : ℕ}

def q (O : Oriented F d) : End K V := 1 - O.p

def Q (O : Oriented F d) (i : I) (x : Vertex K V W) : End K V :=
  (O.axis (some i)).L ∘ₗ x.Q

def P (O : Oriented F d) (i : I) (x : Vertex K V W) : End K V :=
  x.L ∘ₗ (O.axis (some i)).Q

theorem pq (O : Oriented F d) : O.p * O.q = 0 := by rw [q,mul_sub,mul_one,O.pid,sub_self]

theorem qp (O : Oriented F d) : O.q * O.p = 0 := by rw [q,sub_mul,one_mul,O.pid,sub_self]

theorem qid (O : Oriented F d) : O.q * O.q = O.q := by
  change O.q * (1-O.p) = O.q
  rw [mul_sub,mul_one,O.qp,sub_zero]

theorem total (O : Oriented F d) : O.p + O.q = 1 := add_sub_cancel _ _

end Oriented
end RankGap.Transfer
