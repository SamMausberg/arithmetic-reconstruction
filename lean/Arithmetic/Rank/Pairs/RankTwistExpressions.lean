import Arithmetic.Rank.Pairs.RankTwistForward

/-!
Pass from arbitrary word lists to arbitrary polynomials. The argument
also works for matrix-valued coefficients by collecting equal rows.
-/
noncomputable section
namespace Orbit.Words
open RankLoop RankHom NCPoly
variable {D K ι Y Z : Type} [Field K]

structure Expansion (K : Type) [Field K] (p : Expr (Fin 2)) where
  I : Type
  [finite : Fintype I]
  words : I → Word
  scalar : I → K
  computes : ∀ {D : Type} [Fintype D] [DecidableEq D] (M : Pair D K),
    eval M p = ∑ t, scalar t • value M (words t)

attribute [instance] Expansion.finite

def expansion (K : Type) [Field K] (p : Expr (Fin 2)) : Expansion K p := by
  induction p with
  | var i =>
    exact ⟨Unit,fun _ => [i],fun _ => 1,fun M => by simp [eval,value]⟩
  | nat n =>
    refine ⟨Unit,fun _ => [],fun _ => n,?_⟩
    intro D _ _ M
    simp [eval,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  | neg p P =>
    refine ⟨P.I,P.words,fun i => -P.scalar i,?_⟩
    intro D _ _ M
    change -eval M p = _
    simp [P.computes]
  | add p q P Q =>
    refine ⟨P.I ⊕ Q.I,Sum.elim P.words Q.words,Sum.elim P.scalar Q.scalar,?_⟩
    intro D _ _ M
    change eval M p + eval M q = _
    simp [Fintype.sum_sum_type,P.computes,Q.computes]
  | mul p q P Q =>
    refine ⟨P.I × Q.I,fun t => P.words t.1 ++ Q.words t.2,
      fun t => P.scalar t.1 * Q.scalar t.2,?_⟩
    intro D _ _ M
    change eval M p * eval M q = _
    rw [P.computes,Q.computes,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [value,mul_smul]
    exact smul_comm _ _ _

variable [Fintype D] [DecidableEq D] [Fintype ι]
  (P : ι → Expr (Fin 2)) (T : ι → Matrix Y Z K)

def letters (K : Type) [Field K] (P : ι → Expr (Fin 2)) :=
  fun a : Σ i, (expansion K (P i)).I => (expansion K (P a.1)).words a.2

def scale (P : ι → Expr (Fin 2)) (T : ι → Matrix Y Z K) :=
  fun a : Σ i, (expansion K (P i)).I => (expansion K (P a.1)).scalar a.2 • T a.1

theorem polynomial (M : Pair D K) :
    pencil (eval M ∘ P) T = pencil (value M ∘ letters K P) (scale P T) := by
  ext ⟨u,y⟩ ⟨v,z⟩
  simp only [pencil,Matrix.of_apply,Function.comp_apply,Fintype.sum_sigma,letters,scale]
  apply Finset.sum_congr rfl
  intro i _
  rw [(expansion K (P i)).computes,Matrix.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [Matrix.smul_apply]
  ring

theorem poly_order {A B : Pair D K} (h : RankLoop.Order A B) :
    RankHom.Order (eval A ∘ P) (eval B ∘ P) := by
  apply (order_iff _ _).mpr
  intro Y Z _ _ T
  rw [polynomial,polynomial]
  exact monotone h _ (letters K P) _ _ _

end Orbit.Words
