import Arithmetic.Rank.Operators.RankLinearRows

/-!
The graph selector homogenizes the diagonal blocks at an arbitrary matrix.
Compressing this matrix to an identity extracts a genuine fitting matrix.
-/
namespace RankLinear
open RankUniversal.Graphs.Strict RankGap.Graph922 RankGap.Profiles Selector
noncomputable section
variable {α β K : Type*} [Field K] (G : SimpleGraph α)

def graph : Selector (Index α) α := by
  classical
  exact ⟨fun i j => if i = j then some (atRef,atRef) else
    if G.Adj i j then some (atRow,slot i j) else none⟩

variable [Fintype α] [Fintype β]

theorem compress (X : Input α β K) :
    least K G (refBlock X).rank ≤ ((graph G).amp X).rank := by
  classical
  let d := (refBlock X).rank
  obtain ⟨L,R,he⟩ := compression (refBlock X) le_rfl
  let P := (graph G).amp X
  let f (i : α) (u : β) := (i,u)
  let S (i j : α) := P.submatrix (f i) (f j)
  let A : Matrix (α × Fin d) (α × β) K :=
    Matrix.of fun i j => if j.1 = i.1 then L i.2 j.2 else 0
  let B : Matrix (α × β) (α × Fin d) K :=
    Matrix.of fun i j => if i.1 = j.1 then R i.2 j.2 else 0
  have hA (i j : α) (u : Fin d) (v : β) :
      (A*P) (i,u) (f j v) = (L*S i j) u v := by
    simp [A,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,S,f]
  have hB (i j : α) (u v : Fin d) :
      (A*P*B) (i,u) (j,v) = (L*S i j*R) u v := by
    simp [B,Matrix.mul_apply (M := A*P),Matrix.mul_apply (M := L * S i j),
      Fintype.sum_prod_type,mul_ite,←hA,f]
  have hfit : FitsGraph G (A*P*B) := by
    constructor
    · intro i u v
      have hdiag : S i i = refBlock X := by
        ext a b
        simp [S,P,graph,amp,f,refBlock]
      rw [hB,hdiag,he,Matrix.one_apply]
    · intro i j hne hno u v
      have hz : S i j = 0 := by
        ext a b
        simp [S,P,graph,amp,f,hne,hno]
      rw [hB,hz,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
  exact ((minimum K G d).2 ⟨_,hfit,rfl⟩).trans
    ((Matrix.rank_mul_le_left (A*P) B).trans (Matrix.rank_mul_le_right A P))

end
end RankLinear
