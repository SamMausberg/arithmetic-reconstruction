import Arithmetic.Foundations.Coordinates.Pairs18
import Arithmetic.Foundations.Coordinates.Readers18

/-!
# The finite-field storage test

Inputs are tuples of functionals on the sum. The answer to a label is a tuple
of restrictions. A minimum with fixed addresses or with adaptive addresses is
computed over the corresponding class of exact schemes in Readers18.
-/

namespace Maps18

open Module
open scoped TensorProduct

noncomputable section

variable {ι k E V : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]

/-- A retraction onto P killing Q. -/
theorem retract {P Q : Subspace k V} (hd : Disjoint P Q) :
    ∃ r : V →ₗ[k] P, (∀ x : P, r x.val = x) ∧ (∀ y : Q, r y.val = 0) := by
  have h : LinearMap.ker (Q.mkQ.domRestrict P) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.domRestrict_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ x.property hx)
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective _ h
  refine ⟨s.comp Q.mkQ, fun x => LinearMap.congr_fun hs x, fun y => ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr y.property,
      map_zero]

/-- Disjoint test labels give disjoint tensor labels for every target. -/
theorem disjoint_tensors (P P' : Subspace k V) {Q Q' : Subspace k E} (hd : Disjoint Q Q') :
    Disjoint (tensor P Q) (tensor P' Q') := by
  obtain ⟨r, hr, hz⟩ := retract hd
  let p := TensorProduct.map (LinearMap.id : V →ₗ[k] V) (Q.subtype.comp r)
  have fix : p.comp (TensorProduct.map P.subtype Q.subtype) =
      TensorProduct.map P.subtype Q.subtype := by
    apply TensorProduct.ext'
    intro x y
    change x.val ⊗ₜ[k] (r y.val).val = x.val ⊗ₜ[k] y.val
    rw [hr y]
  have kill : p.comp (TensorProduct.map P'.subtype Q'.subtype) = 0 := by
    apply TensorProduct.ext'
    intro x y
    change x.val ⊗ₜ[k] (r y.val).val = 0
    rw [hz y]
    exact TensorProduct.tmul_zero E x.val
  apply Submodule.disjoint_def.mpr
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  have hf : p z = z := by rw [← hx]; exact LinearMap.congr_fun fix x
  have hk : p z = 0 := by rw [← hy]; exact LinearMap.congr_fun kill y
  exact hf.symm.trans hk

/-- The answer to label i in each of N independent instances. -/
def answer (N : ℕ) (P : ι → Subspace k V) (i : ι)
    (x : Fin N → Dual k ↥(⨆ j, P j)) : Fin N → Dual k (P i) :=
  fun t => (x t).comp (Submodule.inclusion (le_iSup P i))

theorem independent_answers (N : ℕ) (P : ι → Subspace k V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) :
    Independent (answer N P) := by
  constructor
  · intro i f
    choose g hg using fun t => LinearMap.exists_extend (f t)
    exact ⟨fun t => (g t).comp (⨆ j, P j).subtype, funext hg⟩
  · intro i j hij f g
    obtain ⟨r, hr, rz⟩ := retract (hd hij)
    obtain ⟨s, hs, sz⟩ := retract (hd hij.symm)
    let a (t : Fin N) := (f t).comp r + (g t).comp s
    refine ⟨fun t => (a t).comp (⨆ l, P l).subtype, ?_, ?_⟩
    · funext t
      apply LinearMap.ext
      intro x
      change f t (r x.val) + g t (s x.val) = f t x
      rw [hr, sz, map_zero, add_zero]
    · funext t
      apply LinearMap.ext
      intro x
      change f t (r x.val) + g t (s x.val) = g t x
      rw [rz, hs, map_zero, zero_add]

/-- Exact q-ary information budget of a label. -/
def budget (N : ℕ) (P : ι → Subspace k V) (i : ι) := N * finrank k (P i)

/-- True requires fixed addresses. False permits arbitrary causal address choices. -/
def lengths (fixed : Bool) (N : ℕ) (P : ι → Subspace k V) : Set ℕ :=
  {m | ∃ r : Scheme k (answer N P) (budget N P) m, fixed = true → r.Fixed}

def excess (fixed : Bool) (N : ℕ) (P : ι → Subspace k V) : ℕ :=
  sInf (lengths fixed N P) - N * finrank k ↥(⨆ i, P i)

section Finite

variable [Finite k] [Fintype ι] [FiniteDimensional k V]

theorem disjoint_optimal (N : ℕ) (P : ι → Subspace k V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) :
    Optimal k (answer N P) (budget N P) (N * ∑ i, finrank k (P i)) := by
  letI : ∀ i, Finite (Dual k (P i)) := fun _ => Module.finite_of_finite k
  rw [Finset.mul_sum]
  apply optimal_independent (independent_answers N P hd)
  intro i
  change Nat.card (Fin N → Dual k (P i)) = Nat.card k ^ (N * finrank k (P i))
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := k),
      Subspace.dual_finrank_eq, ← pow_mul, Nat.mul_comm]

theorem disjoint_minimum (fixed : Bool) (N : ℕ) (P : ι → Subspace k V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) :
    IsLeast (lengths fixed N P) (N * ∑ i, finrank k (P i)) := by
  obtain ⟨⟨r, hr⟩, hl⟩ := disjoint_optimal N P hd
  exact ⟨⟨r, fun _ => hr⟩, fun m ⟨s, _⟩ => hl m s⟩

/-- For pairwise disjoint tests the separate-storage deficit is the true excess. -/
theorem excess_eq_separate [FiniteDimensional k E]
    (fixed : Bool) (N : ℕ) (A : ι → Subspace k V) (Q : ι → Subspace k E)
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) :
    excess fixed N (fun i => tensor (A i) (Q i)) = separate N A Q := by
  letI : Module.Finite k (V ⊗[k] E) :=
    Module.Finite.of_basis ((finBasis k V).tensorProduct (finBasis k E))
  have h := disjoint_minimum fixed N (fun i => tensor (A i) (Q i))
    (fun {_ _} hij => disjoint_tensors _ _ (hd hij))
  unfold excess separate joint
  rw [h.csInf_eq, Nat.mul_sub]

/-- The storage identity with two full extra labels, for both reader classes. -/
theorem growidentity [DecidableEq ι] [FiniteDimensional k E]
    (fixed : Bool) (N : ℕ) (D : ι → Subspace k E) (A : ι → Subspace k V)
    (hD : (⨆ i, D i) = ⊤) :
    excess fixed N (fun i => tensor (plus A i) (test (plus D) i)) =
      N * finrank k (hom D A) := by
  rw [excess_eq_separate fixed N (plus A) (test (plus D))
    (disjoint_tests _ (plus_survives hD)), plus_separate N D A hD]

end Finite
end

universe u
variable {ι k V W : Type u} [Field k] [Finite k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The bounded, pairwise disjoint storage test classifies spanning arrangements.
The same equivalence holds for adaptive and fixed-address readers. -/
theorem growdet_bounded (fixed : Bool) (A : ι → Subspace k V) (B : ι → Subspace k W)
    (ha : (⨆ i, A i) = ⊤) (hb : (⨆ i, B i) = ⊤)
    {d N : ℕ} (hV : finrank k V ≤ d) (hW : finrank k W ≤ d) (hN : 0 < N) :
    (∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E]
      (Q : ι ⊕ Bool → Subspace k E), finrank k E ≤ (Fintype.card ι + 1) * d →
      (Pairwise fun i j => Disjoint (Q i) (Q j)) →
      excess fixed N (fun i => tensor (plus A i) (Q i)) =
        excess fixed N (fun i => tensor (plus B i) (Q i))) ↔
      ∃ e : V ≃ₗ[k] W, ∀ i, (A i).map e.toLinearMap = B i := by
  rw [← separate_tests_iff A B ha hb hV hW hN]
  constructor
  · intro h E _ _ _ Q he hq
    rw [← excess_eq_separate fixed N (plus A) Q hq, ← excess_eq_separate fixed N (plus B) Q hq]
    exact h E Q he hq
  · intro h E _ _ _ Q he hq
    rw [excess_eq_separate fixed N (plus A) Q hq, excess_eq_separate fixed N (plus B) Q hq]
    exact h E Q he hq

end Maps18
