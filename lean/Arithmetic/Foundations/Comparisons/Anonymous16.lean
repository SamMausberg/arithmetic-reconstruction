import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Relabelling a sparse change of a matrix

The rank invariance used in the injection algorithm in *How far apart
are two bases?* holds over any field. We first identify the kernels
after a row permutation of the perturbation only. The argument for
columns follows by transposition.
-/

namespace Anonymous16
open Matrix Module LinearMap Finset
open scoped Classical
noncomputable section

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

def support (x : I → F) : Finset I := univ.filter fun i => x i ≠ 0

def wt (x : I → F) : ℕ := (support x).card

theorem wt_neg (x : I → F) : wt (-x) = wt x := by
  simp [wt, support]

theorem wt_perm (x : I → F) (σ : Equiv.Perm I) : wt (x ∘ σ) = wt x := by
  simp only [wt, support, card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if x i ≠ 0 then 1 else 0)

/-- Every image vector of weight at most t is fixed by this relabelling. -/
def Fixes (M : Matrix I J F) (σ : Equiv.Perm I) (t : ℕ) : Prop :=
  ∀ x, wt (M *ᵥ x) ≤ t → (M *ᵥ x) ∘ σ = M *ᵥ x

/-- Suppose t successive bases of the remaining rows have been removed.
Every unmarked row is in the span of each of these disjoint sets.
Here the span condition is given by explicit coefficient witnesses.
Any permutation fixing the marked rows fixes all short image vectors. -/
theorem marks_fix (M : Matrix I J F) (σ : Equiv.Perm I) (t : ℕ)
    (B : Fin t → Finset I)
    (sep : ∀ a b i, i ∈ B a → i ∈ B b → a = b)
    (span : ∀ i, (∀ a, i ∉ B a) → ∀ a, ∃ c : I → F, ∀ j,
        M i j = ∑ u ∈ B a, c u * M u j)
    (fixed : ∀ a i, i ∈ B a → σ i = i) :
    Fixes M σ t := by
  intro x ht
  let S := support (M *ᵥ x)
  have pinned (i : I) (hi : (M *ᵥ x) i ≠ 0) : σ i = i := by
    by_contra hm
    have outside (a : Fin t) : i ∉ B a := fun ha => hm (fixed a i ha)
    have meet (a : Fin t) : ∃ u, u ∈ B a ∧ u ∈ S := by
      by_contra h
      obtain ⟨c,hc⟩ := span i outside a
      apply hi
      change ∑ j, M i j * x j = 0
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro u hu
      have z : (M *ᵥ x) u = 0 := by
        by_contra ne
        exact h ⟨u,hu,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      exact mul_eq_zero.mpr (.inr z)
    choose g hg using meet
    have inj : Function.Injective g := by
      intro a b e
      exact sep a b (g b) (e ▸ (hg a).1) (hg b).1
    have subset : univ.image g ⊆ S.erase i := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨fun h => outside a (h ▸ (hg a).1), (hg a).2⟩
    have less := Finset.card_le_card subset
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at less
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
    have strict := card_erase_lt_of_mem hiS
    exact (Nat.not_lt_of_ge (show S.card ≤ t from ht)) (less.trans_lt strict)
  funext i
  change (M *ᵥ x) (σ i) = (M *ᵥ x) i
  by_cases h : σ i = i
  · rw [h]
  have e : (M *ᵥ x) i = 0 := by
    by_contra ne
    exact h (pinned i ne)
  rw [e]
  by_contra ne
  exact h (σ.injective (pinned (σ i) ne))

theorem sparse (C : Matrix I J F) (S : Finset I)
    (h : ∀ i ∉ S, ∀ j, C i j = 0) (x : J → F) : wt (C *ᵥ x) ≤ S.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra ns
  apply (mem_filter.mp hi).2
  simp [Matrix.mulVec, dotProduct, h i ns]

theorem row_kernel (M C : Matrix I J F) (σ : Equiv.Perm I) (t : ℕ)
    (fix : Fixes M σ t) (thin : ∀ x, wt (C *ᵥ x) ≤ t) :
    ker (M+C).mulVecLin = ker (M + C.submatrix σ _root_.id).mulVecLin := by
  ext x
  have act : C.submatrix σ _root_.id *ᵥ x = (C *ᵥ x) ∘ σ := rfl
  rw [mem_ker, mem_ker, mulVecLin_apply, mulVecLin_apply, add_mulVec, add_mulVec, act]
  constructor
  · intro h
    have f := fix x (by rw [eq_neg_of_add_eq_zero_left h, wt_neg]; exact thin x)
    rw [← f]
    exact funext fun i => congrFun h (σ i)
  · intro h
    have f := fix x (by rw [eq_neg_of_add_eq_zero_left h, wt_neg, wt_perm]; exact thin x)
    apply funext
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    change (M *ᵥ x) (σ j) + (C *ᵥ x) (σ j) = 0
    rw [← Function.comp_apply (f := M *ᵥ x) (g := σ), f]
    exact congrFun h j

theorem row_rank (M C : Matrix I J F) (σ : Equiv.Perm I) (t : ℕ)
    (fix : Fixes M σ t) (thin : ∀ x, wt (C *ᵥ x) ≤ t) :
    (M+C).rank = (M + C.submatrix σ _root_.id).rank := by
  have a := (M+C).mulVecLin.finrank_range_add_finrank_ker
  have b := (M + C.submatrix σ _root_.id).mulVecLin.finrank_range_add_finrank_ker
  rw [row_kernel M C σ t fix thin] at a
  exact Nat.add_right_cancel (a.trans b.symm)

/-- Only C is relabelled. Neither permutation need preserve M. -/
theorem rectangle_rank (M C : Matrix I J F) (S : Finset I) (T : Finset J)
    (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (rows : ∀ i ∉ S, ∀ j, C i j = 0) (cols : ∀ j ∉ T, ∀ i, C i j = 0)
    (left : Fixes M σ S.card) (right : Fixes Mᵀ τ T.card) :
    (M+C).rank = (M + C.submatrix σ τ).rank := by
  rw [row_rank M C σ S.card left (sparse _ S rows), ← Matrix.rank_transpose,
      ← Matrix.rank_transpose (M + C.submatrix σ τ), transpose_add, transpose_add]
  exact row_rank Mᵀ (C.submatrix σ _root_.id)ᵀ τ T.card right
    (sparse _ T fun j hj i => cols j hj (σ i))

end
end Anonymous16
