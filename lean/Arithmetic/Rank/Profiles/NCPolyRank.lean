import Arithmetic.Rank.Profiles.NCPoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Pi

/-!
Block-diagonal sums add ranks. The rank of a single block column is
the codimension of the common kernel of its constituent expressions.
-/

namespace NCPoly
open Module LinearMap
noncomputable section
variable {ι σ τ β σ' τ' K W V : Type*}

def diagSum (F : Matrix σ τ (Expr ι)) (G : Matrix σ' τ' (Expr ι)) :
    Matrix (σ ⊕ σ') (τ ⊕ τ') (Expr ι) :=
  Matrix.fromBlocks F (Matrix.of fun _ _ => 0) (Matrix.of fun _ _ => 0) G

def stack (f : σ → Expr ι) : Matrix σ Unit (Expr ι) := Matrix.of fun i _ => f i

def common [Field K] [AddCommGroup W] [Module K W]
    (f : σ → Expr ι) (X : ι → End K W) : Submodule K W :=
  ⨅ i, LinearMap.ker (eval X (f i))

@[simp] theorem mem_common [Field K] [AddCommGroup W] [Module K W]
    {f : σ → Expr ι} {X : ι → End K W} {x : W} :
    x ∈ common f X ↔ ∀ i, eval X (f i) x = 0 := by
  simp [common,Submodule.mem_iInf,LinearMap.mem_ker]

theorem map_eval {R S : Type*} [Ring R] [Ring S]
    (h : R →+* S) (X : ι → R) (p : Expr ι) : h (eval X p) = eval (h ∘ X) p := by
  induction p with
  | var i => rfl
  | nat n => exact map_natCast h n
  | neg a ha => exact (map_neg h _).trans (congrArg Neg.neg ha)
  | add a b ha hb =>
    change h (eval X a + eval X b) = eval (h ∘ X) a + eval (h ∘ X) b
    rw [map_add,ha,hb]
  | mul a b ha hb =>
    change h (eval X a * eval X b) = eval (h ∘ X) a * eval (h ∘ X) b
    rw [map_mul,ha,hb]

variable [Field K]

theorem finrank_prod_submodule [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    [FiniteDimensional K W] [FiniteDimensional K V]
    (S : Submodule K W) (T : Submodule K V) :
    finrank K (S.prod T) = finrank K S + finrank K T := by
  let f : S × T →ₗ[K] W × V := S.subtype.prodMap T.subtype
  have h : LinearMap.range f = S.prod T := by
    apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨x.2,y.2⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← h, LinearMap.finrank_range_of_inj hi, finrank_prod]

theorem rank_fromBlocks [Fintype τ] [Fintype τ']
    (A : Matrix σ τ K) (B : Matrix σ' τ' K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := (LinearEquiv.sumArrowLequivProdArrow τ τ' K K).symm
  let T := (Matrix.fromBlocks A 0 0 B).mulVecLin.comp e.toLinearMap
  have hr : LinearMap.range T = LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)
  have hk : LinearMap.ker T = (LinearMap.ker A.mulVecLin).prod (LinearMap.ker B.mulVecLin) := by
    have happ (x : τ → K) (y : τ' → K) :
        T (x,y) = Sum.elim (A.mulVecLin x) (B.mulVecLin y) := by
      change (Matrix.fromBlocks A 0 0 B).mulVecLin (Sum.elim x y) = _
      rw [Matrix.mulVecLin_apply,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,
        Matrix.zero_mulVec,zero_add,add_zero]
      rfl
    apply le_antisymm
    · rintro ⟨x,y⟩ h
      rw [LinearMap.mem_ker,happ] at h
      exact ⟨LinearMap.mem_ker.mpr (funext fun i => congrFun h (Sum.inl i)),
        LinearMap.mem_ker.mpr (funext fun j => congrFun h (Sum.inr j))⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      rw [LinearMap.mem_ker,happ,LinearMap.mem_ker.mp hx,LinearMap.mem_ker.mp hy]
      funext i
      cases i <;> rfl
  have ht := LinearMap.finrank_range_add_finrank_ker T
  rw [hr,hk,finrank_prod_submodule,finrank_prod] at ht
  have h₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  unfold Matrix.rank
  omega

variable [Fintype β] [DecidableEq β]

theorem expand_diagSum (F : Matrix σ τ (Expr ι)) (G : Matrix σ' τ' (Expr ι))
    (X : ι → Matrix β β K) :
    Matrix.reindex (Equiv.sumProdDistrib σ σ' β) (Equiv.sumProdDistrib τ τ' β)
      (expand (diagSum F G) X) = Matrix.fromBlocks (expand F X) 0 0 (expand G X) := by
  ext i j
  rcases i with ⟨i,k⟩|⟨i,k⟩ <;> rcases j with ⟨j,l⟩|⟨j,l⟩
  · rfl
  · change eval X 0 k l = 0
    rw [eval_zero]
    rfl
  · change eval X 0 k l = 0
    rw [eval_zero]
    rfl
  · rfl

@[simp] theorem rank_diagSum [Fintype τ] [Fintype τ']
    (F : Matrix σ τ (Expr ι)) (G : Matrix σ' τ' (Expr ι)) (X : ι → Matrix β β K) :
    rank (diagSum F G) X = rank F X + rank G X := by
  unfold rank
  rw [← Matrix.rank_reindex (Equiv.sumProdDistrib σ σ' β)
    (Equiv.sumProdDistrib τ τ' β), expand_diagSum, rank_fromBlocks]

def actions (X : ι → Matrix β β K) : ι → End K (β → K) :=
  fun i => Matrix.toLinAlgEquiv' (X i)

def matrices (Y : ι → End K (β → K)) : ι → Matrix β β K :=
  fun i => LinearMap.toMatrixAlgEquiv' (Y i)

@[simp] theorem actions_matrices (Y : ι → End K (β → K)) : actions (matrices Y) = Y := by
  funext i
  exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' (Y i)

theorem eval_actions (X : ι → Matrix β β K) (p : Expr ι) :
    (eval X p).mulVecLin = eval (actions X) p :=
  map_eval Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom X p

theorem rank_stack (f : σ → Expr ι) (X : ι → Matrix β β K) :
    rank (stack f) X = finrank K (β → K) - finrank K (common f (actions X)) := by
  let pre : (β → K) →ₗ[K] (Unit × β → K) :=
    { toFun := fun x i => x i.2, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have honto : Function.Surjective pre := by
    intro x
    exact ⟨fun i => x ((),i),rfl⟩
  let T := (expand (stack f) X).mulVecLin.comp pre
  have hr : LinearMap.range T = LinearMap.range (expand (stack f) X).mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr honto)
  have hv (x : β → K) (i : σ) (j : β) : T x (i,j) = eval (actions X) (f i) x j := by
    rw [← eval_actions]
    simp only [T,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,Fintype.sum_unique]
    rfl
  have hk : LinearMap.ker T = common f (actions X) := by
    ext x
    rw [LinearMap.mem_ker,mem_common]
    constructor
    · intro h i
      funext j
      rw [← hv,h]
      rfl
    · intro h
      funext ⟨i,j⟩
      rw [hv,h]
      rfl
  have hdim := T.finrank_range_add_finrank_ker
  rw [hr,hk] at hdim
  unfold rank Matrix.rank
  omega

end
end NCPoly
