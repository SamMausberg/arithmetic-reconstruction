import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
The reduction to the socle in Proposition 4.2, and the iterated division
in Theorem 7.5. Neither argument requires a choice of Smith bases.
-/
namespace Observation

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- Injectivity on a module killed by a power is detected on its submodule
    killed by the first power. Apply to coordinate restriction on C_s. -/
theorem injective_iff (π : R) (s : ℕ) (hn : ∀ x : M, π^s • x = 0)
    (f : M →ₗ[R] N) :
    Function.Injective f ↔ ∀ x, π • x = 0 → f x = 0 → x = 0 := by
  constructor
  · intro hi x _ hx
    exact hi (hx.trans (map_zero f).symm)
  intro h
  have aux : ∀ (j : ℕ) (x : M), π^j • x = 0 → f x = 0 → x = 0 := by
    intro j
    induction j with
    | zero => intro x hx _; simpa using hx
    | succ j ih =>
      intro x hx hfx
      apply h x _ hfx
      apply ih (π • x)
      · rw [← mul_smul, ← pow_succ]; exact hx
      · rw [map_smul, hfx, smul_zero]
  intro x y hxy
  apply sub_eq_zero.mp
  exact aux s (x-y) (hn _) (by rw [map_sub, hxy, sub_self])

/-- After j steps all elements whose jth multiples belong to the starting
    lattice belong to the jth order. The hypothesis on membership follows
    from adjoining (A_i ∩ π B) / π. -/
theorem divided (π : R) (A : ℕ → Set M)
    (step : ∀ (i : ℕ) (x : M), π • x ∈ A i → x ∈ A (i+1)) (j : ℕ)
    (x : M) (hx : π^j • x ∈ A 0) : x ∈ A j := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    apply step
    apply ih
    rw [← mul_smul, ← pow_succ]
    exact hx

/-- The degree rescaling that recovers the phase lattice from the
    character lattice in Appendix H. -/
theorem minimum_exponent (m : ℕ) :
    (∀ j : ℕ, (m+1)/2 ≤ j + (m-2*j)) ∧
    (∃ j : ℕ, (m+1)/2 = j + (m-2*j)) := by
  constructor
  · intro j; omega
  · exact ⟨m/2, by omega⟩

end Observation

namespace Observation
/-- The one-variable step of 4.4. The integer n is the length with this
    coordinate erased and a is the valuation of the resulting ideal. -/
theorem endpoint (n a t s : ℕ) (ht : t ≤ s) (ha : a ≤ s)
    (hn : s-a ≤ n) :
    n - (t-a) = min n (n-(s-a)+(s-t)) := by
  omega

/-- Successive one-step saturations are the colon by the total power.
    This assumes the one-step equality proved by flatness in 7.5. -/
theorem successive_colons {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (π : R) (J : ℕ → Set M)
    (h : ∀ j x, x ∈ J (j+1) ↔ π • x ∈ J j) (j : ℕ) (x : M) :
    x ∈ J j ↔ π^j • x ∈ J 0 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [h, ih, ← mul_smul, ← pow_succ]

/-- A gap in the degrees makes the lower filtered subspace stable.
    Apply with P the pth power on the space of primitives. -/
theorem stable_before_gap {U : Type*} (p a b : ℕ) (F : ℕ → Set U) (P : U → U)
    (h : ∀ j x, x ∈ F j → P x ∈ F (p*j))
    (gap : ∀ t, a ≤ t → t < b → F t = F a)
    (hp : 1 ≤ p) (hb : p*a < b) :
    ∀ x ∈ F a, P x ∈ F a := by
  intro x hx
  have hax := h a x hx
  have ha : a ≤ p*a := by simpa using Nat.mul_le_mul_right a hp
  rwa [gap _ ha hb] at hax

end Observation
