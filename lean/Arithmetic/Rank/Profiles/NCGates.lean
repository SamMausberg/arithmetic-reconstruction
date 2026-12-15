import Arithmetic.Rank.Profiles.NCPoly
import Arithmetic.Rank.Circuits.TransferRank

/-!
Signed bilinear gates. Each occurrence is an ordered left and right
variable. The empty option denotes the multiplicative identity.
-/

namespace NCPoly
open RankGap.Transfer Module

structure Term (Γ : Type*) where
  negative : Bool
  left : Option Γ
  right : Option Γ
  deriving Repr, DecidableEq

abbrev Equation (Γ : Type*) := List (Term Γ)

structure Gates (Γ E σ : Type*) where
  equation : E → Equation Γ
  output : σ → Γ

variable {Γ E σ R K W : Type*}

section Value
variable [Ring R]

def readVar (X : Γ → R) : Option Γ → R
  | none => 1
  | some i => X i

@[simp] theorem readVar_none (X : Γ → R) : readVar X none = 1 := rfl
@[simp] theorem readVar_some (X : Γ → R) (i : Γ) : readVar X (some i) = X i := rfl

def Term.value (X : Γ → R) (t : Term Γ) : R :=
  if t.negative then -(readVar X t.left * readVar X t.right)
  else readVar X t.left * readVar X t.right

def eqValue (X : Γ → R) (e : Equation Γ) : R := (e.map (Term.value X)).sum

@[simp] theorem eqValue_nil (X : Γ → R) : eqValue X [] = 0 := rfl

@[simp] theorem eqValue_cons (X : Γ → R) (a : Term Γ) (e : Equation Γ) :
    eqValue X (a :: e) = a.value X + eqValue X e := by simp [eqValue]

@[simp] theorem eqValue_append (X : Γ → R) (e f : Equation Γ) :
    eqValue X (e ++ f) = eqValue X e + eqValue X f := by simp [eqValue]

def Gates.Sat (P : Gates Γ E σ) (X : Γ → R) : Prop :=
  ∀ i, eqValue X (P.equation i) = 0

end Value

variable [Field K] [AddCommGroup W] [Module K W]

def Gates.Approx (P : Gates Γ E σ) (X : Γ → End K W) (d : ℕ) : Prop :=
  ∀ i, rk (eqValue X (P.equation i)) ≤ d

theorem Gates.Sat.approx {P : Gates Γ E σ} {X : Γ → End K W}
    (h : P.Sat X) (d : ℕ) : P.Approx X d := by
  intro i
  rw [h i,rk_zero]
  exact Nat.zero_le _

end NCPoly
