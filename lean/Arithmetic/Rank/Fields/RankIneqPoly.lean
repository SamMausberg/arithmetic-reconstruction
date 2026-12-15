import Arithmetic.Rank.Fields.RankIneqBasic
namespace RankIneq
open RankUniversal RankUniversal.Postfix NCPoly RankUniversal.Graphs.Strict
noncomputable section
variable {K : Type*} [Field K] {R : Type*} [Ring R] {ι σ τ : Type} {n : ℕ}

abbrev Var (ι : Type) (n m : ℕ) := ι ⊕ (Fin n × Fin m)

def lift {m n : ℕ} : Expr ι → Expr (Var ι n m)
  | .var i => .var (.inl i)
  | .nat i => .nat i
  | .neg p => .neg (lift p)
  | .add p q => .add (lift p) (lift q)
  | .mul p q => .mul (lift p) (lift q)

variable {m d : ℕ} (A : Matrix σ τ (Expr ι)) (B : Matrix (Fin m) (Fin n) (Expr ι))

def residual : Matrix (Fin m) (Fin m) (Expr (Var ι n m)) :=
  Matrix.of fun i j => (if i = j then 1 else 0) -
    sumExpr ((List.finRange n).map fun k => lift (B i k) * Expr.var (.inr (k,j)))

def formula := diagSum (A.map lift) (residual B)

theorem eval_lift (X : Var ι n m → R) (p : Expr ι) :
    eval X (lift p) = eval (X ∘ Sum.inl) p := by
  induction p <;> simp [lift,eval, *]

variable (X : Var ι n m → Matrix (Fin d) (Fin d) K)

def auxiliary : Matrix (Fin n × Fin d) (Fin m × Fin d) K :=
  Matrix.of fun a b => X (.inr (a.1,b.1)) a.2 b.2

theorem expand_residual :
    expand (residual B) X = 1 - (expand B (X ∘ Sum.inl))*auxiliary X := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [expand_apply,residual,Matrix.of_apply,eval_sub,sum_eval,List.map_map]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq,ite_and,Matrix.sum_apply,
    Function.comp_apply,eval_mul,eval_var,eval_lift,Matrix.mul_apply,Fintype.sum_prod_type,
    expand_apply,auxiliary,Matrix.of_apply]
  by_cases he : i = j <;> simp [he,Matrix.one_apply]

variable [Fintype τ]

theorem rank_formula :
    NCPoly.rank (formula A B) X = NCPoly.rank A (X ∘ Sum.inl) +
      (1-(expand B (X ∘ Sum.inl))*auxiliary X).rank := by
  have h : expand (A.map lift) X = expand A (X ∘ Sum.inl) := by
    ext i j; simp [eval_lift]
  rw [formula,rank_diagSum,NCPoly.rank,NCPoly.rank,NCPoly.rank,h,expand_residual]

theorem pointwise (d : ℕ) :
    (∀ X : ι → Matrix (Fin d) (Fin d) K, NCPoly.rank B X ≤ NCPoly.rank A X) ↔
    (∀ X : Var ι n m → Matrix (Fin d) (Fin d) K, m*d ≤ NCPoly.rank (formula A B) X) := by
  constructor
  · intro h X
    rw [rank_formula]
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (compare _ (expand B (X ∘ Sum.inl))).mp (h _) (auxiliary X)
  · intro h X
    apply (compare _ (expand B X)).mpr
    intro V
    let Y : Var ι n m → Matrix (Fin d) (Fin d) K :=
      Sum.elim X (fun p => Matrix.of fun u v => V (p.1,u) (p.2,v))
    have hv := h Y
    rw [rank_formula] at hv
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact hv

theorem bound (K : Type*) [Field K] :
    (∀ d (X : ι → Matrix (Fin d) (Fin d) K), NCPoly.rank B X ≤ NCPoly.rank A X) ↔
    (m:ℝ) ∈ lowerBounds (NCPoly.costs K (formula A B)) := by
  constructor
  · rintro h _ ⟨d,hd,X,rfl⟩
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (pointwise A B d).mp (h d) X
  · intro h d
    apply (pointwise A B d).mpr
    intro X
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · simp
    have hx := h (show (_:ℝ) ∈ NCPoly.costs K (formula A B) from ⟨d,hd,X,rfl⟩)
    rw [le_div_iff₀ (by positivity)] at hx
    exact_mod_cast hx

end
end RankIneq
