import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Free diagonals and the rank of a bordered matrix

We prove the rank identity (3.1) of *Inverting a tournament* over any
field. The residual block may be rectangular and the leading parameter
matrix may be arbitrary. The specialization to a diagonal changes only
the prescribed entries. The second part proves uniqueness of the corner
when bordering a rectangular matrix without increasing its rank.
-/

namespace Schur16
open Matrix LinearMap Module
noncomputable section

variable {F I M N P : Type} [Field F]

private theorem elim_zero (x : M → F) (y : N → F) :
    Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    ext (i|i) <;> rfl

variable [Fintype I] [Fintype N]

theorem block_ker (A : Matrix M I F) (B : Matrix M N F)
    (C : Matrix P I F) (D : Matrix P N F) (x : I ⊕ N → F) :
    x ∈ ker (fromBlocks A B C D).mulVecLin ↔
      A *ᵥ (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr) = 0 ∧
      C *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) = 0 := by
  rw [mem_ker, mulVecLin_apply, fromBlocks_mulVec, elim_zero]

section Schur
variable [DecidableEq I]

/-- Projection onto the last coordinates identifies the two kernels. -/
theorem schur_ker (A E : Matrix I I F) (B : Matrix I N F)
    (C : Matrix M I F) (D : Matrix M N F) (h : A * E = 1) (g : E * A = 1)
    (x : I ⊕ N → F) :
    x ∈ ker (fromBlocks A B C D).mulVecLin ↔
      x ∘ Sum.inl = -(E *ᵥ (B *ᵥ (x ∘ Sum.inr))) ∧
      x ∘ Sum.inr ∈ ker (D - C * E * B).mulVecLin := by
  rw [block_ker]
  have first : A *ᵥ (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr) = 0 ↔
      x ∘ Sum.inl = -(E *ᵥ (B *ᵥ (x ∘ Sum.inr))) := by
    constructor
    · intro a
      have b := congrArg (fun v => E *ᵥ v) (eq_neg_of_add_eq_zero_left a)
      simpa only [mulVec_neg, mulVec_mulVec, g, one_mulVec] using b
    · intro a
      rw [a, mulVec_neg, mulVec_mulVec, h, one_mulVec, neg_add_cancel]
  rw [first]
  apply and_congr_right
  intro hx
  rw [hx, mulVec_neg, mem_ker, mulVecLin_apply, sub_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, add_comm, sub_eq_add_neg]

/-- The usual rank formula for a Schur complement, with explicit inverse. -/
theorem rank_schur (A E : Matrix I I F) (B : Matrix I N F)
    (C : Matrix M I F) (D : Matrix M N F) (h : A * E = 1) (g : E * A = 1) :
    (fromBlocks A B C D).rank = Fintype.card I + (D - C * E * B).rank := by
  let P := ker (fromBlocks A B C D).mulVecLin
  let Q := ker (D - C * E * B).mulVecLin
  have rel (v : P) := (schur_ker A E B C D h g v.val).mp v.property
  let f : P →ₗ[F] Q :=
    { toFun := fun x => ⟨x.val ∘ Sum.inr, (rel x).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y he
    have e : x.val ∘ Sum.inr = y.val ∘ Sum.inr := congrArg Subtype.val he
    have e' : x.val ∘ Sum.inl = y.val ∘ Sum.inl := by rw [(rel x).1, (rel y).1, e]
    apply Subtype.ext
    funext t
    cases t with
    | inl i => exact congrFun e' i
    | inr i => exact congrFun e i
  have surj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    refine ⟨⟨Sum.elim (-(E *ᵥ (B *ᵥ y))) y, ?_⟩, rfl⟩
    exact (schur_ker A E B C D h g _).mpr ⟨rfl,hy⟩
  have eq := (LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq
  have a := (fromBlocks A B C D).mulVecLin.finrank_range_add_finrank_ker
  have b := (D - C * E * B).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_sum] at a
  rw [finrank_pi] at b
  unfold Matrix.rank
  unfold P Q at eq
  omega

/-- The matrix N in equation (3.1), with its first two blocks combined. -/
def gadget (X : Matrix I I F) (U : Matrix M I F)
    (V : Matrix N I F) (K : Matrix M N F) :
    Matrix ((I ⊕ I) ⊕ M) ((I ⊕ I) ⊕ N) F :=
  fromBlocks (fromBlocks X 1 1 0) (fromRows 0 Vᵀ) (fromCols 0 U) K

/-- No assumption on the characteristic of the field is needed. -/
theorem gadget_rank (X : Matrix I I F) (U : Matrix M I F)
    (V : Matrix N I F) (K : Matrix M N F) :
    (gadget X U V K).rank = 2 * Fintype.card I + (K + U * X * Vᵀ).rank := by
  let A : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks X 1 1 0
  let E := fromBlocks (0 : Matrix I I F) 1 1 (-X)
  have h : A * E = 1 := by simp [A, E, fromBlocks_multiply]
  have g : E * A = 1 := by simp [A, E, fromBlocks_multiply]
  have calcE : fromCols (0 : Matrix M I F) U * E * fromRows 0 Vᵀ = -(U * X * Vᵀ) := by
    unfold E
    rw [← fromRows_fromCols_eq_fromBlocks, fromCols_mul_fromRows, Matrix.zero_mul, zero_add,
        mul_fromCols, fromCols_mul_fromRows]
    simp
  unfold gadget
  rw [rank_schur _ E _ _ _ h g, calcE, sub_neg_eq_add, Fintype.card_sum, two_mul]

/-- For X diagonal, the residual block is the prescribed affine family. -/
theorem diagonal_rank (x : I → F) (U : Matrix M I F)
    (V : Matrix N I F) (K : Matrix M N F) :
    (gadget (diagonal x) U V K).rank =
      2 * Fintype.card I + (K + ∑ j, x j • vecMulVec (U.col j) (V.col j)).rank := by
  rw [gadget_rank]
  have e : U * diagonal x * Vᵀ = ∑ j, x j • vecMulVec (U.col j) (V.col j) := by
    ext i l
    rw [mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [vecMulVec, mul_assoc, mul_left_comm]
  rw [e]

end Schur

/-- A full-rank submatrix determines a missing corner of any size.
Even the known block A may be rectangular or singular. -/
theorem corner_unique (A : Matrix M I F) (B : Matrix M N F)
    (C : Matrix P I F) (D E : Matrix P N F)
    (hD : (fromBlocks A B C D).rank = A.rank)
    (hE : (fromBlocks A B C E).rank = A.rank) : D = E := by
  classical
  let T := (fromCols A B).mulVecLin
  have inc : range A.mulVecLin ≤ range T := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Sum.elim v 0, ?_⟩
    simp [T]
  have full (Y : Matrix P N F) (h : (fromBlocks A B C Y).rank = A.rank) :
      range A.mulVecLin = range T ∧ ker (fromBlocks A B C Y).mulVecLin = ker T := by
    let G := (fromBlocks A B C Y).mulVecLin
    have sub : ker G ≤ ker T := by
      intro v hv
      change v ∈ ker (fromBlocks A B C Y).mulVecLin at hv
      rw [← fromRows_fromCols_eq_fromBlocks, mem_ker, mulVecLin_apply,
        fromRows_mulVec, elim_zero] at hv
      exact hv.1
    have a := Submodule.finrank_mono inc
    have b := Submodule.finrank_mono sub
    have t := T.finrank_range_add_finrank_ker
    have g := G.finrank_range_add_finrank_ker
    change finrank F (range G) = finrank F (range A.mulVecLin) at h
    have eq : ker G = ker T := Submodule.eq_of_le_of_finrank_le sub (by omega)
    exact ⟨Submodule.eq_of_le_of_finrank_le inc (by omega), eq⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  let y : N → F := Pi.single j 1
  have third : -(B *ᵥ y) ∈ range A.mulVecLin := by
    rw [(full _ hD).1]
    exact (range T).neg_mem ⟨Sum.elim 0 y, by simp [T]⟩
  obtain ⟨x,hx⟩ := third
  have top : Sum.elim x y ∈ ker T := by
    rw [mem_ker]
    change fromCols A B *ᵥ Sum.elim x y = 0
    rw [fromCols_mulVec_sumElim, ← mulVecLin_apply, hx, neg_add_cancel]
  have last (Y : Matrix P N F) (h : (fromBlocks A B C Y).rank = A.rank) :
      C *ᵥ x + Y *ᵥ y = 0 := by
    have z : Sum.elim x y ∈ ker (fromBlocks A B C Y).mulVecLin := by
      rw [(full _ h).2]
      exact top
    exact ((block_ker _ _ _ _ _).mp z).2
  exact add_left_cancel ((last _ hD).trans (last _ hE).symm)

end
end Schur16
