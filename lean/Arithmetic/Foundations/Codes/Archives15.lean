import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Synchronized matrix operations and the size of a common batch

In the product transform theorem, monomial changes of wires are free.
Equal-length words in two different matrices combine on product indices
and on a disjoint union without increasing the number of calls.
-/

namespace Archives15
open Matrix Finset
open scoped Kronecker

variable {K I J : Type*} [Field K]

abbrev Mat (I K : Type*) := Matrix I I K

/-- Invertible permutation and rescaling of the wires. -/
def Free (A : Mat I K) : Prop :=
  ∃ e : Equiv.Perm I, ∀ i j, A i j ≠ 0 ↔ e i = j

def blocks (A : Mat I K) (B : Mat J K) : Mat (I ⊕ J) K :=
  fromBlocks A 0 0 B

theorem Free.tensor {A : Mat I K} {B : Mat J K} (h : Free A) (g : Free B) :
    Free (A ⊗ₖ B) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.prodCongr e f, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [he, hf]

theorem Free.block {A : Mat I K} {B : Mat J K} (h : Free A) (g : Free B) :
    Free (blocks A B) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.sumCongr e f, ?_⟩
  intro i j
  cases i <;> cases j <;> simp [blocks, he, hf]

variable [Fintype I] [Fintype J]

/-- Exactly n calls, with a free change of wires allowed before and after each. -/
def Word (A : Mat I K) : ℕ → Mat I K → Prop
  | 0, B => Free B
  | n+1, B => ∃ P X, Free P ∧ Word A n X ∧ B = P * A * X

theorem synchronize {L : Type*} [Fintype L]
    (combine : Mat I K → Mat J K → Mat L K)
    (free : ∀ {X Y}, Free X → Free Y → Free (combine X Y))
    (mul : ∀ X X' Y Y', combine (X * X') (Y * Y') =
                               combine X Y * combine X' Y')
    {A X : Mat I K} {B Y : Mat J K} {n : ℕ}
    (h : Word A n X) (g : Word B n Y) :
    Word (combine A B) n (combine X Y) := by
  induction n generalizing X Y with
  | zero =>
    simp only [Word] at h g ⊢
    exact free h g
  | succ n ih =>
    simp only [Word] at h g ⊢
    obtain ⟨P, X', hp, hx, rfl⟩ := h
    obtain ⟨Q, Y', hq, hy, rfl⟩ := g
    exact ⟨combine P Q, combine X' Y', free hp hq, ih hx hy, by rw [mul, mul]⟩

set_option maxHeartbeats 1500000 in
theorem Word.tensor {A X : Mat I K} {B Y : Mat J K} {n : ℕ}
    (h : Word A n X) (g : Word B n Y) :
    Word (A ⊗ₖ B) n (X ⊗ₖ Y) :=
  synchronize (fun (M : Mat I K) (N : Mat J K) => M ⊗ₖ N)
    (fun hx hy => Free.tensor hx hy) (fun P Q S T => mul_kronecker_mul P Q S T) h g

theorem Word.block {A X : Mat I K} {B Y : Mat J K} {n : ℕ}
    (h : Word A n X) (g : Word B n Y) :
    Word (blocks A B) n (blocks X Y) :=
  synchronize blocks Free.block (by
    intro P Q U V
    simp [blocks, fromBlocks_multiply]) h g

/-- Index by individual coordinates rather than by blocks. A lower bound
on the mean number of Fourier axes forces a large common batch. -/
theorem common_batch {α : Type*} (S : Finset α) (j : α → ℕ) (k b : ℕ)
    (upper : ∀ i ∈ S, j i ≤ k)
    (mass : S.card * k ≤ b * ∑ i ∈ S, j i) (hk : 0 < k) :
    S.card ≤ 2*b * (S.filter fun i => k ≤ 2*b*j i).card := by
  have aux : (∑ i ∈ S, 2*b*j i) ≤
      ∑ i ∈ S, (k + if k ≤ 2*b*j i then 2*b*k else 0) := by
    refine sum_le_sum ?_
    intro i hi
    split
    · exact le_trans (Nat.mul_le_mul_left (2*b) (upper i hi)) (Nat.le_add_left _ _)
    · omega
  rw [← mul_sum, sum_add_distrib, sum_const, ← sum_filter, sum_const,
      smul_eq_mul, smul_eq_mul] at aux
  apply Nat.le_of_mul_le_mul_right _ hk
  nlinarith

theorem rank_sum (A B : Mat I K) : (A + B).rank ≤ A.rank + B.rank := by
  have add : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x i
    simp
  unfold Matrix.rank
  rw [add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Substituting a perturbed matrix at all n calls increases the rank
of the error by at most a factor n. -/
theorem Word.perturb {A X : Mat I K} {n : ℕ}
    (h : Word A n X) (B : Mat I K) :
    ∃ Y, Word B n Y ∧ (X - Y).rank ≤ n * (A - B).rank := by
  induction n generalizing X with
  | zero =>
    exact ⟨X, h, by simp⟩
  | succ n ih =>
    obtain ⟨P, X, hp, hx, rfl⟩ := h
    obtain ⟨Y, hy, hr⟩ := ih hx
    refine ⟨P * B * Y, ⟨P, Y, hp, hy, rfl⟩, ?_⟩
    have eq : P * A * X - P * B * Y =
        P * A * (X - Y) + P * (A - B) * Y := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
    rw [eq, Nat.succ_mul]
    exact (rank_sum _ _).trans (Nat.add_le_add ((rank_mul_le_right _ _).trans hr)
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

end Archives15
