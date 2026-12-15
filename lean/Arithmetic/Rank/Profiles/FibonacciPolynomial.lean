import Arithmetic.Rank.Profiles.FibonacciReal
import Arithmetic.Rank.Profiles.NCPolyRank
import Mathlib.Tactic.DeriveFintype

/-!
A concrete 97 by 97 matrix of integer noncommutative polynomials whose
fractional minimum rank is (√5−1)/2, over every field simultaneously.
-/
set_option synthInstance.maxSize 500
set_option maxHeartbeats 1600000

namespace FibonacciRank.Polynomial
open NCPoly

inductive Letter where
  | e | t | u | v | j | k | a | b | c | d
  deriving DecidableEq, Fintype

open Letter

abbrev Pair := Unit ⊕ Unit
abbrev Four := Pair ⊕ Pair
abbrev Twelve := Four ⊕ Four ⊕ Four
abbrev Two (I : Type) := I ⊕ I
abbrev Eight (I : Type) := Two (Two (Two I))
abbrev Side := Unit ⊕ Eight Twelve

def entry (p : Expr Letter) : Matrix Unit Unit (Expr Letter) :=
  Matrix.of fun _ _ => p

def four (p q r s : Expr Letter) : Matrix Four Four (Expr Letter) :=
  diagSum (diagSum (entry p) (entry q)) (diagSum (entry r) (entry s))

def failures : Matrix Twelve Twelve (Expr Letter) :=
  let E := Expr.var e
  let T := Expr.var t
  let U := Expr.var u
  let V := Expr.var v
  let F := 1-E
  diagSum
    (four (E*E-E) (T*E-E*T) (T*U-U*T) (T*V-V*T))
    (diagSum
      (four (E*U-U) (U*Expr.var j-E) (U-Expr.var a*T) (Expr.var b*U-T))
      (four (F*V-V) (V*Expr.var k-F) (V-Expr.var c*(T*E)) (Expr.var d*V-T*E)))

def penalty {I : Type} (F : Matrix I I (Expr Letter)) : Matrix (Two I) (Two I) (Expr Letter) :=
  diagSum F F

def objective : Matrix Side Side (Expr Letter) :=
  diagSum (entry (.var e)) (penalty (penalty (penalty failures)))

theorem size : Fintype.card Side = 97 := by
  simp [Side,Eight,Two,Twelve,Four,Pair]

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

theorem rank_entry (p : Expr Letter) (X : Letter → Matrix β β K) :
    NCPoly.rank (entry p) X = (eval X p).rank := by
  let e' : Unit × β ≃ β :=
    { toFun := Prod.snd
      invFun := fun i => ((),i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Matrix.rank_reindex e' e' (expand (entry p) X)).symm

theorem rank_penalty {I : Type} [Fintype I] (F : Matrix I I (Expr Letter))
    (X : Letter → Matrix β β K) :
    NCPoly.rank (penalty F) X = 2 * NCPoly.rank F X := by
  rw [penalty,rank_diagSum,two_mul]

theorem rank_failures (X : Letter → Matrix β β K) :
    NCPoly.rank failures X =
      errors (X e) (X t) (X u) (X v) (X j) (X k) (X a) (X b) (X c) (X d) := by
  simp only [failures,four,rank_diagSum,rank_entry,eval_var,eval_one,eval_mul,eval_sub,
    errors,base_error]
  omega

theorem rank_objective (X : Letter → Matrix β β K) :
    NCPoly.rank objective X = (X e).rank +
      8 * errors (X e) (X t) (X u) (X v) (X j) (X k) (X a) (X b) (X c) (X d) := by
  rw [objective,rank_diagSum,rank_entry,eval_var,rank_penalty,rank_penalty,rank_penalty,
    rank_failures]
  omega

variable (K : Type*) [Field K]

theorem costs_eq : NCPoly.costs K objective = FibonacciRank.costs K ℝ := by
  ext x
  constructor
  · rintro ⟨n,hn,X,rfl⟩
    exact ⟨n,hn,X e,X t,X u,X v,X j,X k,X a,X b,X c,X d,by rw [rank_objective]⟩
  · rintro ⟨n,hn,E,T,U,V,J,K₀,A,B,C,D,rfl⟩
    let X : Letter → Matrix (Fin n) (Fin n) K
      | .e => E
      | .t => T
      | .u => U
      | .v => V
      | .j => J
      | .k => K₀
      | .a => A
      | .b => B
      | .c => C
      | .d => D
    refine ⟨n,hn,X,?_⟩
    rw [rank_objective]

theorem infimum :
    IsGLB (NCPoly.costs K objective) ((Real.sqrt 5 - 1) / 2) ∧
      (Real.sqrt 5 - 1) / 2 ∉ NCPoly.costs K objective := by
  rw [costs_eq]
  exact fibonacci_real_infimum K

end FibonacciRank.Polynomial
