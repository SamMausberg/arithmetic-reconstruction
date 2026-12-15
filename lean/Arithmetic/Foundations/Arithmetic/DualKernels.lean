import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-!
The valuation step in the proof of Theorem 7.1. Choose coordinates starting
with x,y. The arrays a,b represent the coordinates of x^p,y^p. The error
terms in the tensor identity belong to (π^(2D), β*π^D). The argument uses
only this bound and the uniformizer property of the coefficient ring.
-/
namespace DualKernels

variable {R : Type*} [CommRing R] [IsDomain R] {ι κ : Type*}

omit [IsDomain R] in
private theorem pivot (π : R) (localRing : ∀ x : R, π ∣ x ∨ IsUnit x)
    (D : ℕ) (a : ι → R) :
    (∀ i, π^D ∣ a i) ∨ (∃ r : ℕ, r < D ∧ (∀ i, π^r ∣ a i) ∧
      ∃ i : ι, ∃ u : R, IsUnit u ∧ a i = π^r * u) := by
  classical
  induction D generalizing a with
  | zero => left; simp
  | succ D ih =>
    by_cases h : ∀ i, π ∣ a i
    · choose f hf using h
      rcases ih f with ha | ⟨r, hr, hv, i, u, hu, hi⟩
      · left
        intro i
        rw [hf i, pow_succ']
        exact mul_dvd_mul_left π (ha i)
      · right
        refine ⟨r+1, Nat.succ_lt_succ hr, ?_, i, u, hu, ?_⟩
        · intro j
          rw [hf j, pow_succ']
          exact mul_dvd_mul_left π (hv j)
        · rw [hf i, hi, pow_succ', mul_assoc]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      right
      exact ⟨0, Nat.zero_lt_succ _, by simp, i, a i, (localRing _).resolve_left hi, by simp⟩

/-- Either x^p is zero to precision D, or every coordinate of y^p off the
line Ry is zero to that precision. Only the corner and off-column bounds
of the full tensor congruence are needed. -/
theorem two_powers (π : R) (hp : π ≠ 0) (localRing : ∀ z : R, π ∣ z ∨ IsUnit z)
    (D : ℕ) (a : ι → R) (b : κ → R) (i₀ : ι) (j₀ : κ) (β : R)
    (corner : ∃ s t : R, a i₀ * b j₀ - β = π^(D+D)*s + β*π^D*t)
    (off : ∀ i j, j ≠ j₀ → ∃ s t : R, a i * b j = π^(D+D)*s + β*π^D*t) :
    (∀ i, π^D ∣ a i) ∨ (∀ j, j ≠ j₀ → π^D ∣ b j) := by
  rcases pivot π localRing D a with ha | ⟨r, hr, hv, i, u, hu, hi⟩
  · exact Or.inl ha
  right
  have hD : π^r ∣ π^D := pow_dvd_pow π hr.le
  have hβ : π^r ∣ β := by
    obtain ⟨s,t,he⟩ := corner
    have h : π^r ∣ a i₀ * b j₀ - β := by
      rw [he, pow_add]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD _) _)
    have h' := dvd_sub (dvd_mul_of_dvd_left (hv i₀) (b j₀)) h
    rwa [sub_sub_cancel] at h'
  intro j hj
  obtain ⟨s,t,he⟩ := off i j hj
  obtain ⟨v,hv'⟩ := hD
  obtain ⟨w,hw⟩ := hβ
  have hc : u * b j = π^D * (v*s + w*t) := by
    apply mul_left_cancel₀ (pow_ne_zero r hp)
    calc
      _ = a i * b j := by rw [hi, mul_assoc]
      _ = π^D * π^D * s + β*π^D*t := by rw [he, pow_add]
      _ = _ := by rw [hw, hv']; ring
  obtain ⟨u', inv⟩ := hu.exists_right_inv
  exact ⟨u'*(v*s+w*t), by
    calc
      b j = (u*u')*b j := by rw [inv, one_mul]
      _ = u'*(u*b j) := by ring
      _ = _ := by rw [hc]; ring⟩

end DualKernels
