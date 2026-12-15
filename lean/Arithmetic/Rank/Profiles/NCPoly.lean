import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic

/-!
Small noncommutative expressions and finite block polynomial matrices.
The integer constants are built from natural casts and negation. A block
matrix has separate row and column types and arbitrary variable labels.
-/

namespace NCPoly

inductive Expr (ι : Type*) where
  | var (i : ι)
  | nat (n : ℕ)
  | neg (e : Expr ι)
  | add (a b : Expr ι)
  | mul (a b : Expr ι)
  deriving Repr, DecidableEq

variable {ι σ τ β R K : Type*}

instance : NatCast (Expr ι) := ⟨Expr.nat⟩
instance (n : ℕ) : OfNat (Expr ι) n := ⟨Expr.nat n⟩
instance : Neg (Expr ι) := ⟨Expr.neg⟩
instance : Add (Expr ι) := ⟨Expr.add⟩
instance : Sub (Expr ι) := ⟨fun a b => Expr.add a (Expr.neg b)⟩
instance : Mul (Expr ι) := ⟨Expr.mul⟩

section Evaluation
variable [Ring R] (X : ι → R)

def eval (X : ι → R) : Expr ι → R
  | .var i => X i
  | .nat n => n
  | .neg e => -eval X e
  | .add a b => eval X a + eval X b
  | .mul a b => eval X a * eval X b

@[simp] theorem eval_var (i : ι) : eval X (.var i) = X i := rfl
@[simp] theorem eval_nat (n : ℕ) : eval X (.nat n) = (n:R) := rfl
@[simp] theorem eval_natCast (n : ℕ) : eval X (n:Expr ι) = (n:R) := rfl
@[simp] theorem eval_zero : eval X 0 = 0 := Nat.cast_zero
@[simp] theorem eval_one : eval X 1 = 1 := Nat.cast_one
@[simp] theorem eval_neg (a : Expr ι) : eval X (-a) = -eval X a := rfl
@[simp] theorem eval_add (a b : Expr ι) : eval X (a+b) = eval X a + eval X b := rfl
@[simp] theorem eval_sub (a b : Expr ι) : eval X (a-b) = eval X a - eval X b :=
  (sub_eq_add_neg _ _).symm
@[simp] theorem eval_mul (a b : Expr ι) : eval X (a*b) = eval X a * eval X b := rfl

def evalMatrix (F : Matrix σ τ (Expr ι)) (X : ι → R) : Matrix σ τ R :=
  F.map (eval X)

@[simp] theorem evalMatrix_apply (F : Matrix σ τ (Expr ι)) (i : σ) (j : τ) :
    evalMatrix F X i j = eval X (F i j) := rfl

end Evaluation

section Blocks
variable [Field K] [Fintype β] [DecidableEq β]

def expand (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β K) :
    Matrix (σ × β) (τ × β) K :=
  Matrix.of fun i j => eval X (F i.1 j.1) i.2 j.2

@[simp] theorem expand_apply (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β K)
    (i : σ × β) (j : τ × β) :
    expand F X i j = eval X (F i.1 j.1) i.2 j.2 := rfl

noncomputable def rank [Fintype τ] (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β K) : ℕ :=
  (expand F X).rank

def costs (K : Type*) [Field K] [Fintype τ] (F : Matrix σ τ (Expr ι)) : Set ℝ :=
  {v | ∃ n : ℕ, 0 < n ∧ ∃ X : ι → Matrix (Fin n) (Fin n) K,
    v = (rank F X : ℝ) / (n:ℝ)}

end Blocks
end NCPoly
