import Arithmetic.Rank.Profiles.NCPolyRank

/-!
# Operations on rectangular matrices of noncommutative expressions
Evaluation is by blocks. Distinct variable names give independent
matrix entries and can be used to implement arbitrary block matrices.
-/
namespace NCPoly
noncomputable section

variable {ι κ μ σ τ β R K : Type*}

def rename (f : ι → κ) : Expr ι → Expr κ
  | .var i => .var (f i)
  | .nat n => .nat n
  | .neg a => .neg (rename f a)
  | .add a b => .add (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)

@[simp] theorem eval_rename [Ring R] (f : ι → κ) (X : κ → R) (e : Expr ι) :
    eval X (rename f e) = eval (X ∘ f) e := by
  induction e <;> simp [eval, rename, *]

def relabel (f : ι → κ) (A : Matrix σ τ (Expr ι)) : Matrix σ τ (Expr κ) :=
  A.map (rename f)

def listSum : List (Expr ι) → Expr ι
  | [] => 0
  | x :: xs => x + listSum xs

@[simp] theorem eval_listSum [Ring R] (X : ι → R) (l : List (Expr ι)) :
    eval X (listSum l) = (l.map (eval X)).sum := by
  induction l <;> simp [listSum, *]

def allSum [Fintype τ] (f : τ → Expr ι) : Expr ι :=
  listSum (Finset.univ.toList.map f)

@[simp] theorem eval_allSum [Ring R] [Fintype τ] (X : ι → R) (f : τ → Expr ι) :
    eval X (allSum f) = ∑ t, eval X (f t) := by
  classical
  rw [allSum, eval_listSum, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  rfl

def product [Fintype τ] (A : Matrix σ τ (Expr ι)) (B : Matrix τ μ (Expr ι)) :
    Matrix σ μ (Expr ι) :=
  Matrix.of fun i j => allSum fun k => A i k * B k j

def difference (A B : Matrix σ τ (Expr ι)) : Matrix σ τ (Expr ι) :=
  Matrix.of fun i j => A i j - B i j

def entries (g : σ × τ → ι) : Matrix σ τ (Expr ι) :=
  Matrix.of fun i j => .var (g (i,j))

def cut (A : Matrix (σ × β) (τ × β) K) : σ × τ → Matrix β β K :=
  fun a => Matrix.of fun i j => A (a.1,i) (a.2,j)

def singleBlock (e : Expr ι) : Matrix Unit Unit (Expr ι) := Matrix.of fun _ _ => e

variable [Field K] [Fintype β] [DecidableEq β]

@[simp] theorem expand_relabel (f : ι → κ) (A : Matrix σ τ (Expr ι)) (X : κ → Matrix β β K) :
    expand (relabel f A) X = expand A (X ∘ f) := by
  ext i j
  simp only [expand_apply, relabel, Matrix.map_apply, eval_rename]

@[simp] theorem rank_relabel [Fintype τ] (f : ι → κ) (A : Matrix σ τ (Expr ι))
    (X : κ → Matrix β β K) : rank (relabel f A) X = rank A (X ∘ f) := by
  rw [rank, expand_relabel, rank]

@[simp] theorem expand_product [Fintype τ] (A : Matrix σ τ (Expr ι))
    (B : Matrix τ μ (Expr ι)) (X : ι → Matrix β β K) :
    expand (product A B) X = expand A X * expand B X := by
  ext i j
  simp only [expand_apply, product, Matrix.of_apply, eval_allSum, Matrix.sum_apply,
    eval_mul, Matrix.mul_apply, Fintype.sum_prod_type]

@[simp] theorem expand_difference (A B : Matrix σ τ (Expr ι)) (X : ι → Matrix β β K) :
    expand (difference A B) X = expand A X - expand B X := by
  ext i j
  simp only [expand_apply, difference, Matrix.of_apply, eval_sub, Matrix.sub_apply]

theorem expand_entries (g : σ × τ → ι) (A : Matrix (σ × β) (τ × β) K)
    (X : ι → Matrix β β K) (h : X ∘ g = cut A) :
    expand (entries g) X = A := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : X (g (i,j)) = cut A (i,j) := congrFun h (i,j)
  exact congrArg (fun M ↦ M a b) he

@[simp] theorem rank_singleBlock (e : Expr ι) (X : ι → Matrix β β K) :
    rank (singleBlock e) X = (eval X e).rank := by
  exact Matrix.rank_submatrix (eval X e) (Equiv.punitProd β) (Equiv.punitProd β)

end
end NCPoly
