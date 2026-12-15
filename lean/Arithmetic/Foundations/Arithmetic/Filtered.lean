import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
The coefficient argument in the proof of Theorem 1.2. The inputs are the
two sets of structure constants in a pair of Smith bases. In particular,
the displayed compatibility equations are hypotheses, not definitions of
a group scheme. The proofs do not impose cocommutativity.
-/
namespace SmithFiltration

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Clearing the two powers in a change of basis. -/
theorem above (π : R) (hp : π ≠ 0) {i j : ℕ} {x y : R}
    (h : π^i * x = π^j * y) (hij : i < j) : π ∣ x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  have hx : x = π * (π^k * y) := by
    apply mul_left_cancel₀ (pow_ne_zero i hp)
    rw [h, hk, pow_add, pow_succ]
    ring
  exact ⟨_,hx⟩

/-- The image modulo π of the lattice scaled down by π^j consists
    precisely of vectors supported in weights ≤ j. The left side describes
    a *lift* of the given vector, not divisibility of one fixed lift. -/
theorem level {ι : Type*} (π : R) (hp : π ≠ 0) (a : ι → ℕ) (j : ℕ) (x : ι → R) :
    (∃ z : ι → R, (∀ i, π ∣ x i - z i) ∧ (∀ i, π^(a i) ∣ π^j * z i)) ↔
        (∀ i, j < a i → π ∣ x i) := by
  constructor
  · rintro ⟨z, hx, hz⟩ i hi
    obtain ⟨w,hw⟩ := hz i
    obtain ⟨r,hr⟩ := hx i
    obtain ⟨s,hs⟩ := above π hp hw hi
    refine ⟨r+s, ?_⟩
    rw [mul_add, ← hr, ← hs, sub_add_cancel]
  · intro h
    refine ⟨fun i => if a i ≤ j then x i else 0, ?_, ?_⟩
    · intro i
      by_cases hi : a i ≤ j
      · simp [hi]
      · simpa [hi] using h i (Nat.lt_of_not_ge hi)
    · intro i
      by_cases hi : a i ≤ j
      · simp only [if_pos hi]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π hi) _
      · simp [hi]

/-- Multiplication and comultiplication respect the sum of the weights.
    In each equation the left side is in the ambient basis. -/
theorem structure_constants {ι : Type*} (π : R) (hp : π ≠ 0) (a : ι → ℕ)
    (m m' c c' : ι → ι → ι → R)
    (hm : ∀ i j k, π^(a i) * π^(a j) * m i j k = π^(a k) * m' i j k)
    (hc : ∀ k i j, π^(a k) * c k i j = π^(a i) * π^(a j) * c' k i j) :
    (∀ i j k, a i + a j < a k → π ∣ m i j k) ∧
    (∀ k i j, a k < a i + a j → π ∣ c k i j) := by
  constructor
  · intro i j k h
    exact above π hp (y := m' i j k) (by rw [pow_add, hm]) h
  · intro k i j h
    exact above π hp (y := c' k i j) (by rw [pow_add, hc]) h

end SmithFiltration
