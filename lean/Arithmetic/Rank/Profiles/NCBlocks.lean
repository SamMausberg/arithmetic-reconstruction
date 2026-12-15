import Arithmetic.Rank.Profiles.NCPolyRank
import Arithmetic.Rank.Circuits.TransferRank

/-!
Linear maps written as blocks. The sizes of the blocks and the numbers
of row and column blocks are independent. No positivity or scalar
diagonalization assumptions enter into these estimates.
-/

namespace NCPoly
open RankGap.Transfer Module LinearMap
noncomputable section
open scoped Classical

variable {ι σ τ β K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def block (L : (τ → V) →ₗ[K] (σ → V)) (i : σ) (j : τ) : End K V :=
  (LinearMap.proj i).comp (L.comp (LinearMap.single K (fun _ => V) j))

theorem block_sub (L M : (τ → V) →ₗ[K] (σ → V)) (i : σ) (j : τ) :
    block (L-M) i j = block L i j - block M i j := by
  apply LinearMap.ext
  intro x
  rfl

def diagonalOp (E : σ → End K V) : End K (σ → V) :=
  LinearMap.pi fun i => (E i).comp (LinearMap.proj i)

@[simp] theorem diagonalOp_apply (E : σ → End K V) (x : σ → V) (i : σ) :
    diagonalOp E x i = E i (x i) := rfl

def blockOp [Fintype τ] (A : σ → τ → End K V) : (τ → V) →ₗ[K] (σ → V) :=
  LinearMap.pi fun i => ∑ j, (A i j).comp (LinearMap.proj j)

theorem blockOp_apply [Fintype τ] (A : σ → τ → End K V) (x : τ → V) (i : σ) :
    blockOp A x i = ∑ j, A i j (x j) := by
  simp [blockOp,LinearMap.sum_apply]

theorem block_blockOp [Fintype τ] (A : σ → τ → End K V) (i : σ) (j : τ) :
    block (blockOp A) i j = A i j := by
  apply LinearMap.ext
  intro x
  simp only [block,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.single_apply,blockOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem blockOp_block [Fintype τ] (L : (τ → V) →ₗ[K] (σ → V)) :
    blockOp (block L) = L := by
  apply LinearMap.ext
  intro x
  funext i
  rw [blockOp_apply]
  have h : (∑ j : τ, LinearMap.single K (fun _ => V) j (x j)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [block,LinearMap.comp_apply,LinearMap.proj_apply, ← Finset.sum_apply,
    ← map_sum,h]

theorem block_factor [Fintype σ] (A : σ → σ → End K V) (E : σ → End K V)
    (B : (τ → V) →ₗ[K] (σ → V)) (i : σ) (j : τ) :
    block ((blockOp A).comp ((diagonalOp E).comp B)) i j =
      ∑ r, A i r * (E r * block B r j) := by
  apply LinearMap.ext
  intro x
  simp only [block,LinearMap.comp_apply,LinearMap.proj_apply,blockOp_apply,
    diagonalOp_apply,LinearMap.sum_apply,End.mul_apply]

theorem diagonal_rank [Fintype σ] [FiniteDimensional K V] (E : σ → End K V) :
    rk (diagonalOp E) = ∑ i, rk (E i) := by
  let P := (i : σ) → LinearMap.range (E i)
  let f : P →ₗ[K] (σ → V) :=
    LinearMap.pi fun i => (LinearMap.range (E i)).subtype.comp (LinearMap.proj i)
  have h : LinearMap.range (diagonalOp E) = LinearMap.range f := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨fun i => ⟨_,⟨x i,rfl⟩⟩,rfl⟩
    · rintro _ ⟨y,rfl⟩
      have hx (i : σ) : ∃ x, E i x = (y i).val := (y i).property
      choose x hx using hx
      exact ⟨x,funext hx⟩
  have hi : Function.Injective f := by
    intro x y eq
    exact funext fun i => Subtype.ext (congrFun eq i)
  unfold rk
  rw [h,LinearMap.finrank_range_of_inj hi]
  exact finrank_pi_fintype K

theorem block_rank_le [Fintype σ] [Fintype τ] [FiniteDimensional K V]
    (L : (τ → V) →ₗ[K] (σ → V)) :
    rk L ≤ ∑ i, ∑ j, rk (block L i j) := by
  let R (i : σ) : (τ → V) →ₗ[K] V := ∑ j, (block L i j).comp (LinearMap.proj j)
  have h : L = ∑ i, (LinearMap.single K (fun _ => V) i).comp (R i) := by
    apply LinearMap.ext
    intro x
    funext i
    calc
      L x i = R i x := by exact congrFun (congrArg (fun f => f x) (blockOp_block L).symm) i
      _ = _ := by
        simp [LinearMap.sum_apply,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  apply (rk_sum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (rk_comp_right _ _).trans
  apply (rk_sum _ _).trans
  exact Finset.sum_le_sum (fun _ _ => rk_comp_left _ _)

theorem factor_rank_le [Fintype σ] [Fintype τ] [FiniteDimensional K V]
    (A : σ → σ → End K V) (E : σ → End K V)
    (M : (τ → V) →ₗ[K] (σ → V)) :
    rk ((blockOp A).comp ((diagonalOp E).comp M)) ≤ ∑ i, rk (E i) := by
  rw [← diagonal_rank]
  exact (rk_comp_right _ _).trans (rk_comp_left _ _)

variable [Fintype σ] [Fintype τ] [Fintype β] [DecidableEq β]

omit [Fintype σ] in
theorem block_eval_rank (F : Matrix σ τ (Expr ι)) (X : ι → Matrix β β K) :
    NCPoly.rank F X = rk (blockOp (fun i j => eval (actions X) (F i j))) := by
  let L := (expand F X).mulVecLin
  let M := blockOp (fun i j => eval (actions X) (F i j))
  let e := LinearEquiv.curry K K τ β
  let f := LinearEquiv.curry K K σ β
  have h : f.toLinearMap.comp L = M.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i b
    change (expand F X).mulVecLin x (i,b) = blockOp (fun i j => eval (actions X) (F i j)) (e x) i b
    simp only [blockOp_apply,Finset.sum_apply,←eval_actions,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,expand_apply]
    rfl
  have h' := congrArg LinearMap.range h
  rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ e.range] at h'
  change finrank K (LinearMap.range L) = finrank K (LinearMap.range M)
  rw [← h', LinearEquiv.finrank_map_eq]

end
end NCPoly
