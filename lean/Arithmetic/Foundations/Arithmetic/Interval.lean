import Mathlib.Tactic.Ring

/-! The integer range in Theorem 7.10. Write p = q+1. At a threshold
a the next weight is a+x with 0 ≤ x ≤ c. The next allowance is q*a+p*x.
The first allowance is zero. This file verifies the entire range for
these lists. Realization by Hopf orders is the geometric part of the paper. -/
namespace WeightInterval

def possible (q : ℕ) : ℕ → List ℕ → ℕ → Prop
  | _, [], n => n = 0
  | c, a :: t, n => ∃ x ≤ c, ∃ m, n = x + m ∧ possible q (q*a+(q+1)*x) t m

def largest (q : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | c, a :: t => c + largest q (q*a+(q+1)*c) t

theorem mono (q : ℕ) (t : List ℕ) {c d : ℕ} (h : c ≤ d) :
    largest q c t ≤ largest q d t := by
  induction t generalizing c d with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    exact Nat.add_le_add h (ih (Nat.add_le_add_left (Nat.mul_le_mul_left (q+1) h) _))

theorem interval (q c n : ℕ) (t : List ℕ) :
    possible q c t n ↔ n ≤ largest q c t := by
  induction t generalizing c n with
  | nil => simp [possible, largest]
  | cons a t ih =>
    rw [possible, largest]
    constructor
    · rintro ⟨x, hx, m, rfl, hm⟩
      exact Nat.add_le_add hx (Nat.le_trans ((ih _ _).mp hm)
        (mono q t (Nat.add_le_add_left (Nat.mul_le_mul_left (q+1) hx) _)))
    · intro h
      by_cases r : n ≤ c
      · exact ⟨n,r,0,by omega,(ih _ _).mpr (Nat.zero_le _)⟩
      · exact ⟨c,Nat.le_refl c,n-c,by omega,(ih _ _).mpr (by omega)⟩

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+p*geometric p n

def weighted (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => p^t.length*a + weighted p t

theorem geometric_sum (q n : ℕ) :
    (q+1)^n = 1 + q * geometric (q+1) n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih => rw [pow_succ,ih,geometric]; ring

theorem total (q c : ℕ) (t : List ℕ) :
    t.sum + largest q c t =
      weighted (q+1) t + c * geometric (q+1) t.length := by
  induction t generalizing c with
  | nil => simp [weighted, largest, geometric]
  | cons a t ih =>
    rw [List.sum_cons, largest, weighted, List.length_cons, geometric, geometric_sum]
    rw [show ∀ x : ℕ, a + t.sum + (c+x) = a+c+(t.sum+x) by intro x; omega, ih]
    ring

theorem range_iff (q n : ℕ) (t : List ℕ) :
    possible q 0 t n ↔ t.sum + n ≤ weighted (q+1) t := by
  have h := total q 0 t
  rw [Nat.zero_mul, Nat.add_zero] at h
  rw [interval, ← h]
  omega
end WeightInterval
