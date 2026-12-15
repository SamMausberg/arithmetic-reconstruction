import Arithmetic.Rank.Algebraic.RankAlgebraicRanks

/-!
One output polynomial plus c copies of every test polynomial on a block
diagonal. An absolute error bound and uniformly bounded total defect
on arbitrarily large substitutions imply the desired real infimum.
-/
namespace RankAlgebraic
open RankGap.Transfer NCPoly Module LinearMap
noncomputable section
open scoped Classical

variable {ι τ β K : Type*} [Fintype τ] [Fintype β] [DecidableEq β] [Field K]

def rankAt (X : ι → Matrix β β K) (p : Expr ι) := (eval X p).rank

theorem rankAt_eq (X : ι → Matrix β β K) (p : Expr ι) :
    rankAt X p = rk (eval (actions X) p) := by
  rw [← eval_actions]
  rfl

def defect (f : τ → Expr ι) (X : ι → Matrix β β K) := ∑ r, rankAt X (f r)

def diagonal (f : τ → Expr ι) : Matrix τ τ (Expr ι) :=
  Matrix.of fun i j => if i = j then f i else 0

theorem diagonal_cost (X : ι → Matrix β β K) (f : τ → Expr ι) :
    NCPoly.rank (diagonal f) X = defect f X := by
  let Y := fun i => eval (actions X) (f i)
  have he : blockOp (fun i j => eval (actions X) (diagonal f i j)) = diagonalOp Y := by
    apply LinearMap.ext
    intro x
    funext i
    rw [blockOp_apply,diagonalOp_apply,Finset.sum_eq_single i]
    · simp [diagonal,Y]
    · intro j _ h
      simp [diagonal,Ne.symm h]
    · simp
  rw [block_eval_rank,he,diagonal_rank]
  simp only [defect,rankAt_eq,Y]

def charge (f : τ → Expr ι) (c : ℕ) (p : Expr ι) :
    Matrix (Unit ⊕ Fin c × τ) (Unit ⊕ Fin c × τ) (Expr ι) :=
  diagonal (Sum.elim (fun _ => p) (fun t => f t.2))

theorem charge_rank (f : τ → Expr ι) (c : ℕ) (p : Expr ι) (X : ι → Matrix β β K) :
    NCPoly.rank (charge f c p) X = rankAt X p + c * defect f X := by
  simp [charge,diagonal_cost,defect,Fintype.sum_sum_type,Fintype.sum_prod_type]

def Stable (K : Type*) [Field K] (f : τ → Expr ι) (c : ℕ) (p : Expr ι) (a : ℝ) :=
  ∀ {n : ℕ} (X : ι → Matrix (Fin n) (Fin n) K),
    |(rankAt X p:ℝ)-a*n| ≤ ((c*defect f X:ℕ):ℝ)

def Cheap (K : Type*) [Field K] (f : τ → Expr ι) (d : ℕ) :=
  ∀ k : ℕ, ∃ n > k, ∃ X : ι → Matrix (Fin n) (Fin n) K, defect f X ≤ d

theorem infimum {f : τ → Expr ι} {c d : ℕ} {p : Expr ι} {a : ℝ}
    (hs : Stable K f c p a) (hc : Cheap K f d) :
    IsGLB (NCPoly.costs K (charge f c p)) a := by
  constructor
  · rintro _ ⟨n,hn,X,rfl⟩
    rw [charge_rank,le_div_iff₀ (by positivity : (0:ℝ) < n),Nat.cast_add]
    linarith only [(abs_le.mp (hs X)).1]
  · intro v hv
    by_contra! h
    have hx : 0 < v-a := sub_pos.mpr h
    obtain ⟨k,hk⟩ := exists_nat_gt (2*((c*d:ℕ):ℝ)/(v-a))
    obtain ⟨n,hn,X,he⟩ := hc k
    have hn' := Nat.zero_lt_of_lt hn
    have hu : v ≤ (NCPoly.rank (charge f c p) X:ℝ) / n := hv ⟨n,hn',X,rfl⟩
    rw [charge_rank,le_div_iff₀ (by positivity : (0:ℝ)<n),Nat.cast_add] at hu
    have hi := (div_lt_iff₀ hx).mp (hk.trans (Nat.cast_lt.mpr hn))
    have hd : ((c*defect f X:ℕ):ℝ) ≤ ((c*d:ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left c he)
    linarith only [hi,hu,hd,(abs_le.mp (hs X)).2]

end
end RankAlgebraic
