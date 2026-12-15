import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OcticIndex

/-- The middle layer of the index form, computed by taking the
resultant of the two quadratic factors above a fixed value of z. -/
theorem square_identity {A : Type*} [CommRing A] (u v d z : A) :
    (u^2 + z*v^2)^2 + 4*z*d^2*(d^2 - 2*u*v) =
      (u^2 - z*v^2)^2 + 4*z*(d^2-u*v)^2 := by ring

set_option maxHeartbeats 2000000 in
/-- The quadratic norm condition over the residue field at 3.
The coordinates are taken in the basis (1,w), with w²=w+1. -/
theorem residue_three :
    ∀ x y a b : ZMod 3,
      x^2 + y^2 - a^2 + 4*a*b + b^2 = 1 →
      2*x*y + y^2 + 2*a^2 + 2*a*b + 3*b^2 = 0 →
      x^2 + x*y - y^2 ≠ 2 := by
  decide +kernel

/-- In the range of possible small indices the three local conditions
leave exactly two triples. -/
theorem small_triples (a b c : ℤ)
    (ha : -16 < a ∧ a < 16) (hb : -16 < b ∧ b < 16)
    (hc : -16 < c ∧ c < 16)
    (ha5 : a % 5 = 1) (hb5 : b % 5 = 1) (hc5 : c % 5 = 1)
    (ha2 : a % 2 = 1) (hb4 : b % 4 = 1) (hc4 : c % 4 = 1)
    (ha3 : a % 3 ≠ 2) :
    (a = 1 ∨ a = -9) ∧ b = 1 ∧ c = 1 := by
  omega

/-- Every class at the larger period is reached by lifting its residue
at the smaller period. This is the completeness step in the sieve. -/
theorem lift_residue (x m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    ∃ j < r, x % (m*r) = x % m + j*m := by
  let y := x % (m*r)
  have hy : y < m*r := Nat.mod_lt _ (Nat.mul_pos hm hr)
  refine ⟨y / m, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hy)
  · have h : y % m = x % m := Nat.mod_mod_of_dvd x (dvd_mul_right m r)
    change y = _
    rw [← h, Nat.mul_comm (y/m), Nat.mod_add_div]

private theorem signed_divisor (q : ℤ) (hq : q % 8 = 5)
    (h : q ∣ 7 ∨ q ∣ 15 ∨ q ∣ 23 ∨ q ∣ 31) :
    q = -3 ∨ q = 5 := by
  have hq' : q.natAbs ≤ 31 := by
    rcases h with h | h | h | h <;>
      have ht := Int.natAbs_le_of_dvd_ne_zero h (by decide) <;> omega
  have alt : q = -27 ∨ q = -19 ∨ q = -11 ∨ q = -3 ∨ q = 5 ∨
      q = 13 ∨ q = 21 ∨ q = 29 := by omega
  rcases alt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

/-- The signed radicands allowed by the three index layers.
Here A is the absolute value of the first signed factor. -/
theorem radicands (q A b c : ℤ) (hq : q % 8 = 5)
    (ha : 0 < A) (ha2 : A % 2 = 1) (hb : b % 4 = 1) (hc : c % 8 = 1)
    (hb' : -16 < b ∧ b < 16) (hc' : -16 < c ∧ c < 16)
    (hsize : -16 < A*b*c ∧ A*b*c < 16)
    (h1 : q ∣ A^2-b) (h2 : q ∣ 16*b^2-c) :
    q = -3 ∨ q = 5 := by
  have bs : b = -15 ∨ b = -11 ∨ b = -7 ∨ b = -3 ∨ b = 1 ∨
      b = 5 ∨ b = 9 ∨ b = 13 := by omega
  have cs : c = -15 ∨ c = -7 ∨ c = 1 ∨ c = 9 := by omega
  have shape : (b = 1) ∨ (c = 1 ∧ (A = 1 ∨
      (A = 3 ∧ b = -3) ∨ (A = 5 ∧ b = -3) ∨ (A = 3 ∧ b = 5))) := by
    rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases cs with rfl|rfl|rfl|rfl <;> omega
  apply signed_divisor q hq
  rcases shape with rfl | ⟨rfl,hl⟩
  · rcases cs with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inr (by norm_num at h2; exact h2)))
    · exact Or.inr (Or.inr (Or.inl (by norm_num at h2; exact h2)))
    · exact Or.inr (Or.inl (by norm_num at h2; exact h2))
    · exact Or.inl (by norm_num at h2; exact h2)
  · right; left
    rcases hl with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h := Int.dvd_add h2 (dvd_mul_of_dvd_left h1 (16*(1+b)))
      ring_nf at h
      exact h
    · have ht := Int.dvd_sub (dvd_mul_of_dvd_left h1 12) h2
      norm_num at ht
      exact dvd_trans ht (one_dvd _)
    · have ht := Int.dvd_sub (dvd_mul_of_dvd_left h1 46) (dvd_mul_of_dvd_left h2 9)
      norm_num at ht
      exact dvd_trans ht (one_dvd _)
    · have ht := Int.dvd_sub (dvd_mul_of_dvd_left h1 100) h2
      norm_num at ht
      exact dvd_trans ht (one_dvd _)

end OcticIndex
