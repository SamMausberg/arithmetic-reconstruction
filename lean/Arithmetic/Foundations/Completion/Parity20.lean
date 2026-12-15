import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The numerical step of the eight-index cut argument

The nonempty blocks remaining after restriction have dimensions d i ≥ 2.
The parity bound charges d i / 2 rounded down. Write z for the dimension
removed, D for the dimension spanned by all blocks, e for their excess
total dimension, and y for the dimension of the common annihilator.
The first step precedes cancellation of the restricted forms in each
block. Only the second step uses the retained pair counts a i.
-/

namespace Parity20

variable {ι : Type*} {s : Finset ι} {d a : ι → ℕ} {z D e y : ℕ}

/-- A block of dimension at least two costs at least a third of its
dimension in the parity bound. -/
theorem dimension_bound (hd : ∀ i ∈ s, 2 ≤ d i) :
    ∑ i ∈ s, d i ≤ 3 * ∑ i ∈ s, d i / 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have := hd i hi
  omega

/-- Before using pair counts, the overlap and removed dimension sum
to at most one. No bound on the number of blocks is needed as input. -/
theorem overlap
    (hd : ∀ i ∈ s, 2 ≤ d i)
    (hpar : z + ∑ i ∈ s, d i / 2 ≤ 3)
    (hlow : 8 ≤ D + 2 * z)
    (hsum : ∑ i ∈ s, d i = D + e) :
    e + z ≤ 1 := by
  have h := dimension_bound hd
  omega

/-- The only dimension for which twice the dimension exceeds five
times the parity charge is three. A fourth pair pays the difference. -/
theorem block_bound {d a : ℕ} (hd : 2 ≤ d) (ha : d ≤ a)
    (h : ¬ (d = 3 ∧ a = 3)) : 3 * d ≤ 5 * (d / 2) + a := by
  omega

/-- The count of discarded coordinates gives the upper bound on the
number of retained pairs. An independent block of dimension three with
exactly three pairs then exists, and y equals z. -/
theorem three_pair_block
    (hd : ∀ i ∈ s, 2 ≤ d i)
    (hpar : z + ∑ i ∈ s, d i / 2 ≤ 3)
    (hlow : 8 ≤ D + 2 * z)
    (hsum : ∑ i ∈ s, d i = D + e)
    (hy : y + D + z = 8)
    (ha : ∀ i ∈ s, d i ≤ a i)
    (hcount : ∑ i ∈ s, a i ≤ D + z) :
    e = 0 ∧ y = z ∧ ∃ i ∈ s, d i = 3 ∧ a i = 3 := by
  have he := overlap hd hpar hlow hsum
  have hda : ∑ i ∈ s, d i ≤ ∑ i ∈ s, a i := Finset.sum_le_sum ha
  have hup := dimension_bound hd
  refine ⟨by omega, by omega, ?_⟩
  by_contra hn
  have h : ∑ i ∈ s, 3 * d i ≤ ∑ i ∈ s, (5 * (d i / 2) + a i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact block_bound (hd i hi) (ha i hi) (fun h => hn ⟨i, hi, h⟩)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  omega

section Subspaces
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (B : ι → Submodule K V)

theorem rank_sum_le (t : Finset ι) :
    finrank K (t.sup B : Submodule K V) ≤ ∑ j ∈ t, finrank K (B j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (B i) (t.sup B)
    omega


/-- Each block meets the sum of the others in dimension at most one.
This step uses only the parity and expansion bounds. -/
theorem block_intersection [DecidableEq ι]
    (hd : ∀ j ∈ s, 2 ≤ finrank K (B j))
    (hpar : z + ∑ j ∈ s, finrank K (B j) / 2 ≤ 3)
    (hlow : 8 ≤ finrank K (s.sup B : Submodule K V) + 2 * z)
    {i : ι} (hi : i ∈ s) :
    finrank K (B i ⊓ (s.erase i).sup B : Submodule K V) + z ≤ 1 := by
  have hrest := rank_sum_le B (s.erase i)
  have hall := dimension_bound hd
  have hj := Submodule.finrank_sup_add_finrank_inf_eq (B i) ((s.erase i).sup B)
  rw [← Finset.sup_insert, Finset.insert_erase hi] at hj
  have hsum := s.add_sum_erase (fun j => finrank K (B j)) hi
  simp only at hsum
  omega

/-- Applied to subspaces, expansion on the common annihilator gives
y ≤ z, while the discarded coordinates give y + ∑ a i ≤ 8. These
bounds force directness of the sum and exhibit the required block. -/
theorem cut_dimensions
    (hd : ∀ i ∈ s, 2 ≤ finrank K (B i))
    (hpar : z + ∑ i ∈ s, finrank K (B i) / 2 ≤ 3)
    (hy : y + finrank K (s.sup B : Submodule K V) + z = 8)
    (hexpand : y ≤ z)
    (ha : ∀ i ∈ s, finrank K (B i) ≤ a i)
    (hcount : y + ∑ i ∈ s, a i ≤ 8) :
    (∑ i ∈ s, finrank K (B i)) = finrank K (s.sup B : Submodule K V) ∧
      y = z ∧ ∃ i ∈ s, finrank K (B i) = 3 ∧ a i = 3 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (rank_sum_le B s)
  obtain ⟨he0, hrest⟩ := three_pair_block hd hpar (by omega) he hy ha (by omega)
  exact ⟨by omega, hrest⟩

end Subspaces

end Parity20
