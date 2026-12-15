import Arithmetic.Rank.Fields.RankPrimeSystem
import Arithmetic.Rank.Machines.RankClockEncode

/-!
The individual noncommutative polynomials of the program. For each
two-input identity both input columns are tested on the common subspace.
-/
namespace RankUniversal.Calendar.Polynomial
open NCPoly LinearMap Module
open RankClock.Polynomial (row col square)
noncomputable section

inductive Letter (ι : Type*) where
  | O | Q | Q' | A | P | H | Y | Z | Z' | F | V | D | L | T
  | X (i : ι) | B (i : ι) | C (i : ι)
  | S₀ | S₁ | I₀ | I₁ | U₀ | U₁ | J₀ | J₁
  | R₀₀ | R₀₁ | R₁₀ | R₁₁ | M₀₀ | M₀₁ | M₁₀ | M₁₁
  deriving DecidableEq, Fintype

inductive Failure (ι : Type*) where
  | inv | weightInv | kill | detect
  | start₀₀ | start₀₁ | start₁₀ | start₁₁
  | undo₀₀ | undo₀₁ | undo₁₀ | undo₁₁
  | active₀ | active₁ | clock₀ | clock₁ | weightClock₀ | weightClock₁
  | init (i : ι) | test (i : ι) | test' (i : ι) | step₀ (i : ι) | step₁ (i : ι)
  | initO | stepO₀ | stepO₁ | hitO | missO
  | readUndo₀₀ | readUndo₀₁ | readUndo₁₀ | readUndo₁₁
  | readA₀ | readA₁ | readFirst₀ | readFirst₁ | readSecond₀ | readSecond₁ | readD₀ | readD₁
  | readClock₀₀ | readClock₀₁ | readClock₁₀ | readClock₁₁
  | readWeight₀₀ | readWeight₀₁ | readWeight₁₀ | readWeight₁₁
  | commP | commB (i : ι) | commU₀ | commU₁ | commF₀ | commF₁ | commJ₀ | commJ₁ | commT
  | commR₀₀ | commR₀₁ | commR₁₀ | commR₁₁
  deriving DecidableEq, Fintype

variable {ι K W : Type*}

def e : Letter ι → Expr (Letter ι) := Expr.var

def transition (p : Schedule ι) (i : ι) : Expr (Letter ι) :=
  p.op (e .Z) (e .Z') (e .H) (e .Q) (fun j => e (.X j)) (fun j => e (.B j)) i

def rel (p : Schedule ι) : Failure ι → Expr (Letter ι)
  | .inv => e .Z' * e .Z - 1
  | .weightInv => e .V * e .F - e .A
  | .kill => e .P * (e .V * (e .H - 1))
  | .detect => e .Y * (e .H - 1) - (e .A - e .P)
  | .start₀₀ => e .I₀ * e .S₀ - e .P
  | .start₀₁ => e .I₀ * e .S₁
  | .start₁₀ => e .I₁ * e .S₀
  | .start₁₁ => e .I₁ * e .S₁ - e .P
  | .undo₀₀ => e .J₀ * e .U₀ - (e .A - e .P)
  | .undo₀₁ => e .J₀ * e .U₁
  | .undo₁₀ => e .J₁ * e .U₀
  | .undo₁₁ => e .J₁ * e .U₁ - (e .A - e .P)
  | .active₀ => e .A * e .U₀ - e .U₀
  | .active₁ => e .A * e .U₁ - e .U₁
  | .clock₀ => e .H * e .U₀ - e .U₀ * (e .Z' * e .H)
  | .clock₁ => e .H * e .U₁ - e .U₁ * (e .Z' * e .H)
  | .weightClock₀ => e .U₀ - e .F * (e .U₀ * (e .V * (e .H - 1)))
  | .weightClock₁ => e .U₁ - e .F * (e .U₁ * (e .V * (e .H - 1)))
  | .init i => e (.X i) * e .P - e .P
  | .test i => e (.B i) * (e .V * (e (.X i) - 1))
  | .test' i => e (.C i) * (e (.X i) - 1) - (1 - e (.B i))
  | .step₀ i => e (.X i) * e .J₀ - e .J₀ * transition p i
  | .step₁ i => e (.X i) * e .J₁ - e .J₁ * transition p i
  | .initO => e .O * e .P - e .P
  | .stepO₀ => e .O * e .J₀ - e .J₀ * (e .O + 1)
  | .stepO₁ => e .O * e .J₁ - e .J₁ * (e .O + 1)
  | .hitO => e .Q * e .O
  | .missO => e .Q' * e .O - (1 - e .Q)
  | .readUndo₀₀ => e .M₀₀ * e .R₀₀ + e .M₀₁ * e .R₁₀ - e .D
  | .readUndo₀₁ => e .M₀₀ * e .R₀₁ + e .M₀₁ * e .R₁₁
  | .readUndo₁₀ => e .M₁₀ * e .R₀₀ + e .M₁₁ * e .R₁₀
  | .readUndo₁₁ => e .M₁₀ * e .R₀₁ + e .M₁₁ * e .R₁₁ - e .D
  | .readA₀ => e .A * e .R₀₀ - e .R₀₀
  | .readA₁ => e .A * e .R₀₁ - e .R₀₁
  | .readFirst₀ => e (.B p.first) * e .R₀₀ - e .R₀₀
  | .readFirst₁ => e (.B p.first) * e .R₀₁ - e .R₀₁
  | .readSecond₀ => e (.B p.second) * e .R₀₀ - e .R₀₀
  | .readSecond₁ => e (.B p.second) * e .R₀₁ - e .R₀₁
  | .readD₀ => e .D * e .R₁₀ - e .R₁₀
  | .readD₁ => e .D * e .R₁₁ - e .R₁₁
  | .readClock₀₀ => e .H * e .R₀₀ - e .R₀₀ * e .L
  | .readClock₀₁ => e .H * e .R₀₁ - e .R₀₁ * e .L
  | .readClock₁₀ => e .L * e .R₁₀ - e .Z * (e .R₁₀ * e .L)
  | .readClock₁₁ => e .L * e .R₁₁ - e .Z * (e .R₁₁ * e .L)
  | .readWeight₀₀ => e .F * e .R₀₀ - e .R₀₀ * e .T
  | .readWeight₀₁ => e .F * e .R₀₁ - e .R₀₁ * e .T
  | .readWeight₁₀ => e .T * e .R₁₀ - e .R₁₀ * (e .T * (e .Z * e .L - 1))
  | .readWeight₁₁ => e .T * e .R₁₁ - e .R₁₁ * (e .T * (e .Z * e .L - 1))
  | .commP => e .P * (e .V * e .Z) - e .Z * (e .P * e .V)
  | .commB i => e (.B i) * (e .V * e .Z) - e .Z * (e (.B i) * e .V)
  | .commU₀ => e .U₀ * e .Z - e .Z * e .U₀
  | .commU₁ => e .U₁ * e .Z - e .Z * e .U₁
  | .commF₀ => e .F * (e .U₀ * (e .V * e .Z)) - e .Z * (e .F * (e .U₀ * e .V))
  | .commF₁ => e .F * (e .U₁ * (e .V * e .Z)) - e .Z * (e .F * (e .U₁ * e .V))
  | .commJ₀ => e .J₀ * e .Z - e .Z * e .J₀
  | .commJ₁ => e .J₁ * e .Z - e .Z * e .J₁
  | .commT => e .T * e .Z - e .Z * e .T
  | .commR₀₀ => e .R₀₀ * e .Z - e .Z * e .R₀₀
  | .commR₀₁ => e .R₀₁ * e .Z - e .Z * e .R₀₁
  | .commR₁₀ => e .R₁₀ * e .Z - e .Z * e .R₁₀
  | .commR₁₁ => e .R₁₁ * e .Z - e .Z * e .R₁₁

def target : Option Bool → Expr (Letter ι)
  | none => e .D - 1
  | some false => e .L - 1
  | some true => e .T - 1

theorem eval_transition [Field K] [AddCommGroup W] [Module K W]
    (p : Schedule ι) (X : Letter ι → End K W) (i : ι) :
    eval X (transition p i) =
      p.op (X .Z) (X .Z') (X .H) (X .Q) (fun j => X (.X j)) (fun j => X (.B j)) i := by
  simp only [transition,Schedule.op,eval_add,eval_sub,eval_mul,Rule.eval_op,eval_one]
  rfl

end
end RankUniversal.Calendar.Polynomial
