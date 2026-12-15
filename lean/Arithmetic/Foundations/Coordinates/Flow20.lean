import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic.Linarith

/-!
# Selecting edges by the dimension of their sum

An edge e contributes a vector in a subspace W e. We select a single
set of edges that works for every vector in the sum of these spaces.
For a star, projections to the leaf coordinates bound the dimension
already supplied by the star. The last step uses the numerical upper
bound on the dimension of the full sum.
-/

namespace Flow20
open Module Submodule

variable {K E V ι : Type*} [Field K]
  [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

def part (W : ι → Submodule K E) (A : Finset ι) : Submodule K E :=
  ⨆ i ∈ A, W i

theorem part_le (W : ι → Submodule K E) (A : Finset ι) :
    part W A ≤ ⨆ i, W i := by
  exact iSup_le fun i => iSup_le fun _ => le_iSup W i

theorem edge_le {W : ι → Submodule K E} {A : Finset ι} {i : ι} (hi : i ∈ A) :
    W i ≤ part W A := le_iSup_of_le i (le_iSup (fun _ : i ∈ A => W i) hi)

/-- Starting with any prescribed set, at most the remaining codimension
many extra edges suffice to span the full image. -/
theorem complete_edges [FiniteDimensional K E] (W : ι → Submodule K E) (A : Finset ι) :
    ∃ B : Finset ι, A ⊆ B ∧ part W B = ⨆ i, W i ∧
      B.card + finrank K (part W A) ≤ A.card + finrank K (⨆ i, W i : Submodule K E) := by
  classical
  generalize hk : finrank K (⨆ i, W i : Submodule K E) - finrank K (part W A) = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hfull : part W A = ⨆ i, W i
    · exact ⟨A, Finset.Subset.refl _, hfull, by rw [hfull]⟩
    have grows : ∃ i, ¬ W i ≤ part W A := by
      by_contra! hall
      exact hfull (le_antisymm (part_le W A) (iSup_le hall))
    obtain ⟨i, hi⟩ := grows
    have hnew : i ∉ A := fun h => hi (edge_le h)
    have lt : part W A < part W (insert i A) := by
      unfold part
      rw [Finset.iSup_insert]
      exact lt_of_le_not_ge le_sup_right fun h => hi (le_trans le_sup_left h)
    have inc := finrank_lt_finrank_of_lt lt
    have upper := finrank_mono (part_le W (insert i A))
    obtain ⟨B, hB, eq, hb⟩ := ih _ (show
      finrank K (⨆ i, W i : Submodule K E) - finrank K (part W (insert i A)) < k by omega)
      (insert i A) rfl
    rw [Finset.card_insert_of_notMem hnew] at hb
    exact ⟨B, (Finset.subset_insert i A).trans hB, eq, by omega⟩

/-- The selected set permits one vector per edge, irrespective of
the dimension contributed by that edge. -/
theorem decompose {W : ι → Submodule K E} {B : Finset ι}
    (hb : part W B = ⨆ i, W i) (x : E) (hx : x ∈ ⨆ i, W i) :
    ∃ f : ∀ i, W i, ∑ i ∈ B, (f i : E) = x := by
  rw [← hb] at hx
  exact (Submodule.mem_iSup_finset_iff_exists_sum W x).mp hx

/-- The ith leaf map is injective on its own edge and vanishes on
the other edges in the star. -/
theorem independent_star [FiniteDimensional K E] (W : ι → Submodule K E) (A : Finset ι)
    (leaf : ι → E →ₗ[K] V)
    (hinj : ∀ i ∈ A, Disjoint (W i) (LinearMap.ker (leaf i)))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → W j ≤ LinearMap.ker (leaf i)) :
    finrank K (part W A) = ∑ i ∈ A, finrank K (W i) := by
  classical
  have aux : ∀ B : Finset ι, B ⊆ A →
      finrank K (part W B) = ∑ i ∈ B, finrank K (W i) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [part]
    | @insert i B hnew ih =>
      intro hs
      have hi := hs (Finset.mem_insert_self i B)
      have hb := (Finset.subset_insert i B).trans hs
      have hk : part W B ≤ LinearMap.ker (leaf i) := by
        refine iSup_le fun j => iSup_le fun hj => hoff i hi j (hb hj) ?_
        exact fun eq => hnew (eq.symm ▸ hj)
      have hd := (hinj i hi).mono_right hk
      have eq := finrank_sup_add_finrank_inf_eq (W i) (part W B)
      rw [hd.eq_bot] at eq
      simp only [finrank_bot, add_zero] at eq
      rw [Finset.sum_insert hnew, ← ih hb, ← eq]
      unfold part
      rw [Finset.iSup_insert]
  exact aux A (Finset.Subset.refl _)

/-- If each leaf image contains the intersection with the central
upper space H, the star saves at least the sum of the intersection
dimensions. The additive form avoids truncated subtraction. -/
theorem star_bound [FiniteDimensional K E] [FiniteDimensional K V]
    (W : ι → Submodule K E) (A : Finset ι)
    (leaf : ι → E →ₗ[K] V) (H : Submodule K V) (U : ι → Submodule K V)
    (hinj : ∀ i ∈ A, Disjoint (W i) (LinearMap.ker (leaf i)))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → W j ≤ LinearMap.ker (leaf i))
    (honto : ∀ i ∈ A, H ⊓ U i ≤ (W i).map (leaf i)) :
    A.card * finrank K H + (∑ i ∈ A, finrank K (U i)) ≤
      finrank K (part W A) + A.card * finrank K V := by
  rw [independent_star W A leaf hinj hoff]
  have hi : ∀ i ∈ A, finrank K H + finrank K (U i) ≤
      finrank K (W i) + finrank K V := by
    intro i h
    have h₁ := (finrank_mono (honto i h)).trans (finrank_map_le (leaf i) (W i))
    have h₂ := finrank_le (H ⊔ U i)
    have eq := finrank_sup_add_finrank_inf_eq H (U i)
    omega
  have sum := Finset.sum_le_sum hi
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] using sum

/-- Here n=m-1, u is the largest upper dimension and c is the number
of selected edges. -/
theorem scalar_bound {n u c : ℕ} (hn : 1 ≤ n)
    (hr : c + n ≤ (n + 1) * u) (hs : c + n * u ≤ n * n + u) :
    2 * c ≤ n * n + 1 := by
  by_cases h : 2 * u ≤ n + 1
  · nlinarith [Nat.mul_le_mul_left (n + 1) h]
  · have q := Nat.mul_le_mul_left (n - 1) (le_of_not_ge h)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at q
    have h₁ := Nat.mul_le_mul_right (2*u) hn
    have h₂ := Nat.mul_le_mul_right (n+1) hn
    rw [Nat.one_mul] at h₁ h₂
    nlinarith [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂]

variable [FiniteDimensional K E]

/-- A surjective summation map bounds the dimension of the edge image. -/
theorem full_rank (W : ι → Submodule K E) (σ : E →ₗ[K] V)
    (hsurj : Function.Surjective σ) (hzero : ∀ i, W i ≤ LinearMap.ker σ) :
    finrank K (⨆ i, W i : Submodule K E) + finrank K V ≤ finrank K E := by
  have h := finrank_mono (iSup_le hzero)
  have hs := σ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hs
  rw [Nat.add_comm, ← hs]
  exact Nat.add_le_add_left h _

/-- For the simplex application take E to be the direct sum of the upper
spaces and σ to be addition. The edges in A form the chosen star.
The hypotheses on the projections concern only those edges. -/
theorem simplex_bound [FiniteDimensional K V] (W : ι → Submodule K E) (A : Finset ι)
    (σ : E →ₗ[K] V) (leaf : ι → E →ₗ[K] V)
    (H : Submodule K V) (U : ι → Submodule K V)
    (hn : 1 ≤ finrank K V) (hsize : A.card = finrank K V)
    (hdim : finrank K E ≤ finrank K H + ∑ i ∈ A, finrank K (U i))
    (hmax : ∀ i ∈ A, finrank K (U i) ≤ finrank K H)
    (hsurj : Function.Surjective σ) (hzero : ∀ i, W i ≤ LinearMap.ker σ)
    (hinj : ∀ i ∈ A, Disjoint (W i) (LinearMap.ker (leaf i)))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → W j ≤ LinearMap.ker (leaf i))
    (honto : ∀ i ∈ A, H ⊓ U i ≤ (W i).map (leaf i)) :
    ∃ B : Finset ι, 2 * B.card ≤ finrank K V * finrank K V + 1 ∧
      ∀ x ∈ (⨆ i, W i), ∃ f : ∀ i, W i, ∑ i ∈ B, (f i : E) = x := by
  obtain ⟨B, _, hB, hb⟩ := complete_edges W ∅
  obtain ⟨C, _, hC, hc⟩ := complete_edges W A
  have small : ∃ D : Finset ι, part W D = ⨆ i, W i ∧
      D.card ≤ B.card ∧ D.card ≤ C.card := by
    rcases le_total B.card C.card with h | h
    · exact ⟨B, hB, le_rfl, h⟩
    · exact ⟨C, hC, h, le_rfl⟩
  obtain ⟨D, eq, hDB, hDC⟩ := small
  refine ⟨D, ?_, fun x hx => decompose eq x hx⟩
  have r := full_rank W σ hsurj hzero
  have q := star_bound W A leaf H U hinj hoff honto
  have m := Finset.sum_le_sum hmax
  rw [Finset.sum_const, smul_eq_mul] at m
  rw [hsize] at m hc q
  rw [Finset.card_empty] at hb
  apply scalar_bound (u := finrank K H) hn
  · rw [Nat.succ_mul]
    omega
  · omega

end Flow20
