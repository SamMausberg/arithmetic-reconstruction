import Arithmetic.Foundations.Coordinates.Iso18
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two extra copies of the ambient space

We construct pairwise disjoint tests, prove pairwise disjointness of the
resulting tensor labels, and compute their separate-storage redundancy.
The comparison with minimum storage by arbitrary readers is a separate step.
-/

namespace Maps18

open Module
noncomputable section

variable {ι k E V W : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Add two copies of the ambient space as new labels. -/
def plus (D : ι → Subspace k E) : ι ⊕ Bool → Subspace k E
  | .inl i => D i
  | .inr _ => ⊤

theorem plus_spans (D : ι → Subspace k E) : (⨆ i, plus D i) = ⊤ :=
  top_unique (le_iSup (plus D) (.inr true))

theorem plus_hom (D : ι → Subspace k E) (A : ι → Subspace k V) :
    hom (plus D) (plus A) = hom D A := by
  ext f
  constructor
  · exact fun h i => h (.inl i)
  · rintro h (i | b) x hx
    · exact h i x hx
    · exact Submodule.mem_top

/-- After deleting any two labels the remaining spaces still span. -/
def survives (D : ι → Subspace k E) : Prop :=
  ∀ i j (S : Subspace k E), (∀ l, l ≠ i → l ≠ j → D l ≤ S) → S = ⊤

theorem plus_survives {D : ι → Subspace k E} (hD : (⨆ i, D i) = ⊤) :
    survives (plus D) := by
  rintro (i | b) (j | c) S h
  · exact top_unique (h (.inr true) (by simp) (by simp))
  · exact top_unique (h (.inr (!c)) (by simp) (by simp))
  · exact top_unique (h (.inr (!b)) (by simp) (by simp))
  · apply top_unique
    rw [← hD]
    exact iSup_le fun i => h (.inl i) (by simp) (by simp)

section Separation

variable [Fintype ι] [DecidableEq ι] (D : ι → Subspace k E) (A : ι → Subspace k V)

/-- Prescribe the i-th component and keep the j-th component zero. -/
theorem relation_away (hd : survives D) {i j : ι} (hij : i ≠ j) (x : D i) :
    ∃ y : rel D, coord D i y = x ∧ coord D j y = 0 := by
  let U : Subspace k (∀ l, D l) :=
    LinearMap.ker (LinearMap.proj i) ⊓ LinearMap.ker (LinearMap.proj j)
  have hr : U.map (total D) = ⊤ := by
    apply hd i j
    intro l hli hlj z hz
    refine Submodule.mem_map.mpr ⟨Pi.single l ⟨z, hz⟩, ?_, total_single D l ⟨z, hz⟩⟩
    exact ⟨Pi.single_eq_of_ne hli.symm _, Pi.single_eq_of_ne hlj.symm _⟩
  have hx : x.val ∈ U.map (total D) := hr.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, hz'⟩ := Submodule.mem_map.mp hx
  have hzi : z i = 0 := hz.1
  have hzj : z j = 0 := hz.2
  have hy : Pi.single i x - z ∈ rel D := by
    rw [LinearMap.mem_ker, map_sub, total_single, hz', sub_self]
  refine ⟨⟨_, hy⟩, ?_, ?_⟩
  · change (Pi.single i x : ∀ l, D l) i - z i = x
    simp [hzi]
  · change (Pi.single i x : ∀ l, D l) j - z j = 0
    simp [hzj, hij.symm]

theorem disjoint_tests (hd : survives D) :
    Pairwise fun i j => Disjoint (test D i) (test D j) := by
  intro i j hij
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨f, rfl⟩ ⟨g, h⟩
  have hf : f = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hi, hj⟩ := relation_away D hd hij x
    have he := LinearMap.congr_fun h y
    rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply, hi, hj, map_zero] at he
    exact he.symm
  rw [hf, map_zero]

theorem disjoint_blocks (hd : survives D) :
    Pairwise fun i j => Disjoint (LinearMap.range (block D A i))
      (LinearMap.range (block D A j)) := by
  intro i j hij
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨f, rfl⟩ ⟨g, h⟩
  have hf : f = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hi, hj⟩ := relation_away D hd hij x
    have he := LinearMap.congr_fun h y
    rw [block_apply, block_apply, hi, hj, map_zero] at he
    exact Subtype.ext he.symm
  rw [hf, map_zero]

theorem disjoint_tensor_tests [FiniteDimensional k E] [FiniteDimensional k V]
    (hd : survives D) :
    Pairwise fun i j => Disjoint (tensor (A i) (test D i)) (tensor (A j) (test D j)) := by
  intro i j hij
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  apply (contraction k V (rel D)).injective
  rw [map_zero]
  apply (Submodule.disjoint_def.mp (disjoint_blocks D A hd hij))
  · rw [← tensor_block]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  · rw [← tensor_block]
    exact Submodule.mem_map.mpr ⟨x, hy, rfl⟩


/-- A single surviving label contributes the full product dimension. -/
theorem tensor_test_dim [FiniteDimensional k E] [FiniteDimensional k V]
    (hd : survives D) {i j : ι} (hij : i ≠ j) :
    finrank k (tensor (A i) (test D i)) = finrank k (A i) * finrank k (D i) := by
  have hf : Function.Injective (block D A i) := by
    intro f g h
    apply LinearMap.ext
    intro x
    obtain ⟨y, hi, _⟩ := relation_away D hd hij x
    have he := LinearMap.congr_fun h y
    rw [block_apply, block_apply, hi] at he
    exact Subtype.ext he
  rw [← (contraction k V (rel D)).finrank_map_eq]
  change finrank k ((tensor (A i) (test D i)).map (contract k V (rel D))) = _
  rw [tensor_block, LinearMap.finrank_range_of_inj hf, finrank_linearMap, Nat.mul_comm]

theorem test_dim (hd : survives D) {i j : ι} (hij : i ≠ j) :
    finrank k (test D i) = finrank k (D i) := by
  have hs : Function.Surjective (coord D i) := by
    intro x
    obtain ⟨y, hy, _⟩ := relation_away D hd hij x
    exact ⟨y, hy⟩
  unfold test
  rw [LinearMap.finrank_range_of_inj (LinearMap.dualMap_injective_of_surjective hs),
    Subspace.dual_finrank_eq]

end Separation

section Cost

variable [Fintype ι]

/-- Separate storage of N copies above the joint information dimension. -/
def separate (N : ℕ) (A : ι → Subspace k V) (Q : ι → Subspace k E) : ℕ :=
  N * ((∑ i, finrank k (tensor (A i) (Q i))) - joint A Q)

theorem separate_eq (N : ℕ) (A : ι → Subspace k V) (B : ι → Subspace k W)
    (Q : ι → Subspace k E) (e : V ≃ₗ[k] W) (he : ∀ i, (A i).map e.toLinearMap = B i) :
    separate N A Q = separate N B Q := by
  unfold separate
  rw [joint_eq A B Q e he]
  have hd (i : ι) : finrank k (tensor (A i) (Q i)) = finrank k (tensor (B i) (Q i)) := by
    rw [← (TensorProduct.congr e (LinearEquiv.refl k E)).finrank_map_eq, tensor_transport, he]
  simp_rw [hd]

variable [DecidableEq ι] [FiniteDimensional k E] [FiniteDimensional k V]

theorem plus_separate (N : ℕ) (D : ι → Subspace k E) (A : ι → Subspace k V)
    (hD : (⨆ i, D i) = ⊤) :
    separate N (plus A) (test (plus D)) = N * finrank k (hom D A) := by
  have hd (i : ι ⊕ Bool) : finrank k (tensor (plus A i) (test (plus D) i)) =
      finrank k (plus A i) * finrank k (plus D i) := by
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
      cases i with
      | inl x => exact ⟨.inr true, by simp⟩
      | inr b => exact ⟨.inr (!b), by simp⟩
    exact tensor_test_dim (plus D) (plus A) (plus_survives hD) hij
  unfold separate
  simp_rw [hd]
  rw [← growkernel _ _ (plus_spans D), plus_hom, Nat.add_sub_cancel_left]

/-- Exact dimension of the test space, including the two auxiliary labels. -/
theorem plus_test_space (D : ι → Subspace k E) :
    finrank k (Dual k (rel (plus D))) = (∑ i, finrank k (D i)) + finrank k E := by
  have h := (total (plus D)).finrank_range_add_finrank_ker
  rw [total_range _ (plus_spans D), finrank_top, finrank_pi_fintype,
      Fintype.sum_sum_type, Fintype.sum_bool] at h
  simp only [plus, finrank_top] at h
  rw [Subspace.dual_finrank_eq]
  unfold rel
  apply Nat.add_left_cancel (n := finrank k E)
  exact h.trans (by omega)

theorem plus_test_bound (D : ι → Subspace k E) {d : ℕ} (hd : finrank k E ≤ d) :
    finrank k (Dual k (rel (plus D))) ≤ (Fintype.card ι + 1) * d := by
  rw [plus_test_space, Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add _ hd
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => finrank k (D i)) d
    (fun i _ => (D i).finrank_le.trans hd)

end Cost
end

universe u
variable {ι k V W : Type u} [Field k] [Finite k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Bounded, pairwise disjoint tests suffice for the separate-storage criterion. -/
theorem separate_tests_iff (A : ι → Subspace k V) (B : ι → Subspace k W)
    (ha : (⨆ i, A i) = ⊤) (hb : (⨆ i, B i) = ⊤)
    {d N : ℕ} (hV : finrank k V ≤ d) (hW : finrank k W ≤ d) (hN : 0 < N) :
    (∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E]
      (Q : ι ⊕ Bool → Subspace k E), finrank k E ≤ (Fintype.card ι + 1) * d →
      (Pairwise fun i j => Disjoint (Q i) (Q j)) →
      separate N (plus A) Q = separate N (plus B) Q) ↔
      ∃ e : V ≃ₗ[k] W, ∀ i, (A i).map e.toLinearMap = B i := by
  constructor
  · intro h
    apply (bounded_tests_iff A B ha hb hV hW).mp
    intro E _ _ _ D hD hd
    have he := h _ (test (plus D)) (plus_test_bound D hd)
      (disjoint_tests _ (plus_survives hD))
    rw [plus_separate N D A hD, plus_separate N D B hD] at he
    exact Nat.eq_of_mul_eq_mul_left hN he
  · rintro ⟨e, he⟩ E _ _ _ Q _ _
    apply separate_eq N (plus A) (plus B) Q e
    rintro (i | b)
    · exact he i
    · exact (Submodule.map_top _).trans e.range

end Maps18
