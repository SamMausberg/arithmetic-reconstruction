import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card

/-!
# The number of terms of an equation

Represent a polynomial by a finite set of exponent vectors and a coefficient
function nonzero on that set. Scaling coordinate i by a parameter extracts a
whole slice of the support. The extracted polynomial still contains the
original power of that coordinate.
-/
namespace Terms22
open Finset Polynomial

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable (P : (ι → K) → Prop) (c : (ι → ℕ) → K)

def value (m : ι → ℕ) (x : ι → K) : K := c m * ∏ j, x j ^ m j

/-- Vanishing throughout the k-coordinate neighbourhood of P. -/
def Vanishes (k : ℕ) (S : Finset (ι → ℕ)) : Prop :=
  ∀ x, P x → ∀ W : Finset ι, W.card ≤ k → ∀ y : ι → K,
  (∀ j, j ∉ W → y j = x j) → ∑ m ∈ S, value c m y = 0

variable [Infinite K] {P c} {k : ℕ} {S : Finset (ι → ℕ)}

theorem slice (h : Vanishes P c (k+1) S) (i : ι) (e : ℕ) :
    Vanishes P c k (S.filter fun m => m i = e) := by
  intro x px W hw y hy
  have zero : (∑ m ∈ S, monomial (m i) (value c m y)) = (0 : K[X]) := by
    apply Polynomial.funext
    intro t
    let z : ι → K := fun j => y j * (if i = j then t else 1)
    have hz : ∀ j, j ∉ insert i W → z j = x j := by
      intro j hj
      have hi : i ≠ j := fun eq => hj (by rw [eq]; simp)
      have hj' : j ∉ W := fun ha => hj (mem_insert_of_mem ha)
      simp [z, hi, hy j hj']
    have bound := (card_insert_le i W).trans (Nat.add_le_add_right hw 1)
    rw [eval_finset_sum, eval_zero, ← h x px _ bound z hz]
    refine sum_congr rfl ?_
    intro m _
    rw [eval_monomial]
    have aux : (∏ j, (if i = j then t else 1) ^ m j) = t ^ m i := by
      simpa only [ite_pow, one_pow] using
        (Fintype.prod_ite_eq i (fun j => t ^ m j))
    simp only [value, z, mul_pow, prod_mul_distrib, aux, mul_assoc]
  have H := congrArg (fun f : K[X] => f.coeff e) zero
  simpa only [sum_filter, finset_sum_coeff, coeff_monomial, coeff_zero] using H

/-- A base estimate for P is multiplied by at least two at each further change. -/
theorem growth {b : ℕ} (ones : P (fun _ => 1))
    (base : ∀ T : Finset (ι → ℕ), T.Nonempty → (∀ m ∈ T, c m ≠ 0) →
      Vanishes P c 0 T → b ≤ T.card)
    (ne : S.Nonempty) (nz : ∀ m ∈ S, c m ≠ 0) (h : Vanishes P c k S) :
    b * 2^k ≤ S.card := by
  classical
  induction k generalizing S with
  | zero => simpa using base S ne nz h
  | succ k ih =>
    have pair : 1 < S.card := by
      by_contra! le
      obtain ⟨a, ha⟩ := card_eq_one.mp
        (le_antisymm le (card_pos.mpr ne))
      subst S
      have eq := h _ ones ∅ (by simp) (fun _ => 1) (fun _ _ => rfl)
      apply nz a (by simp)
      simpa [value] using eq
    obtain ⟨a, ha, d, hd, ad⟩ := one_lt_card.mp pair
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ d i := by
      by_contra! eq
      exact ad (funext eq)
    let T (e : ℕ) := S.filter fun m => m i = e
    have est : ∀ m ∈ S, b * 2^k ≤ (T (m i)).card := by
      intro m hm
      exact ih ⟨m, mem_filter.mpr ⟨hm,rfl⟩⟩
        (fun v hv => nz v (mem_filter.mp hv).1) (slice h i (m i))
    have disj : Disjoint (T (a i)) (T (d i)) := by
      refine disjoint_left.mpr ?_
      intro m h₁ h₂
      exact hi ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have sub : T (a i) ∪ T (d i) ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    rw [pow_succ, ← mul_assoc, mul_two]
    have lim := card_le_card sub
    rw [card_union_of_disjoint disj] at lim
    exact (Nat.add_le_add (est a ha) (est d hd)).trans lim

theorem exponential (ones : P (fun _ => 1)) (ne : S.Nonempty)
    (nz : ∀ m ∈ S, c m ≠ 0) (h : Vanishes P c k S) : 2^k ≤ S.card := by
  simpa using growth (b := 1) ones (fun _ ht _ _ => card_pos.mpr ht) ne nz h

end Terms22
