import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Reading a block optimum one vector at a time

We test equalities of column combinations against all linear functionals.
For a finite-dimensional column space this is the usual model of the
tensor product as linear maps from the dual.  The supplied biorthogonal
functionals exist on any independent list by extending it to a basis.
The lemmas require neither a basis common to the candidate spaces
nor an assumption that tensor coefficients were scalar multiples.
-/

namespace Columns17

variable {K E V J : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [Fintype J] [DecidableEq J]

def represented (a : J → E) (T : J → Submodule K V) (x : E) (v : V) :=
  ∃ u : J → V, (∀ j, u j ∈ T j) ∧
    ∀ f : E →ₗ[K] K, ∑ j, f (a j) • u j = f x • v

def covered (a : J → E) (T : J → Submodule K V) (x : E) (v : V) :=
  ∃ c : J → K, (∀ j, c j ≠ 0 → v ∈ T j) ∧
    ∀ f : E →ₗ[K] K, ∑ j, f (a j) * c j = f x

variable {a : J → E} {T : J → Submodule K V} {x : E} {v : V}

omit [DecidableEq J] in
theorem lift (h : covered a T x v) : represented a T x v := by
  obtain ⟨c, hc, sum⟩ := h
  refine ⟨fun j => c j • v, fun j => ?_, fun f => ?_⟩
  · by_cases e : c j = 0
    · simp [e]
    · exact (T j).smul_mem _ (hc j e)
  · simp_rw [← mul_smul]
    rw [← Finset.sum_smul, sum f]

theorem detect (l : J → E →ₗ[K] K)
    (dual : ∀ i j, l i (a j) = if i = j then 1 else 0)
    (hv : v ≠ 0) (h : represented a T x v) : covered a T x v := by
  obtain ⟨u, hu, sum⟩ := h
  have factor (j : J) : u j = (l j x) • v := by
    simpa [dual, ite_smul] using sum (l j)
  refine ⟨fun j => l j x, fun j hj => ?_, fun f => ?_⟩
  · have hm := (T j).smul_mem (l j x)⁻¹ (hu j)
    simpa [factor, inv_smul_smul₀ hj] using hm
  · have he := sum f
    simp_rw [factor, ← mul_smul] at he
    rw [← Finset.sum_smul] at he
    exact smul_left_injective K hv he

theorem profile_iff (l : J → E →ₗ[K] K)
    (dual : ∀ i j, l i (a j) = if i = j then 1 else 0)
    (U : Submodule K V) :
    (∀ v ∈ U, represented a T x v) ↔ (∀ v ∈ U, v ≠ 0 → covered a T x v) := by
  constructor
  · exact fun h v hmem hn => detect l dual hn (h v hmem)
  · intro h v hmem
    by_cases he : v = 0
    · subst v
      exact ⟨fun _ => 0, fun j => (T j).zero_mem, fun f => by simp⟩
    exact lift (h v hmem he)
end Columns17
