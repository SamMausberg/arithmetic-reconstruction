import Arithmetic.Rank.Profiles.FibonacciRank

/-!
All-field lower bound for the twelve approximate Fibonacci equations.
The coefficient field K of the matrices is arbitrary. The auxiliary ordered
field L holds the positive root r of r² + r = 1, for instance L = ℝ.
The terminal bound follows at a plateau of two integer rank sequences, so
the argument needs neither a limit nor the Archimedean property.
-/

namespace FibonacciRank
open Matrix

variable {L : Type*} [Field L] [LinearOrder L] [IsOrderedRing L]

theorem step {r x x' y t t' u v d : L}
    (hr : 0 < r) (hroot : r^2+r=1) (hu : |x-t'| ≤ u) (hv : |y-x'| ≤ v)
    (hd : |x+y-t| ≤ d) :
    |(x-r*t)+r*(x'-r*t')| ≤ r*(u+v+d) := by
  have key : (x-r*t)+r*(x'-r*t') = r^2*(x-t') + -(r*(y-x')) + r*(x+y-t) := by
    linarith only [congrArg (· * x) hroot]
  have hl : r^2 ≤ r := by
    by_contra! h
    have h' : r < 1 := by linarith only [hroot, h, hr]
    nlinarith only [h,h',hr]
  rw [key]
  apply (abs_add_le _ _).trans
  apply (add_le_add_right (abs_add_le _ _) _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hr]
  rw [mul_add r (u+v), mul_add r u]
  exact add_le_add (add_le_add (mul_le_mul hl hu (abs_nonneg _) hr.le)
    (mul_le_mul_of_nonneg_left hv hr.le)) (mul_le_mul_of_nonneg_left hd hr.le)

theorem barrier {r a b δ : L} (hroot : r^2+r=1)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hab : a+b ≤ 3*δ) (j : ℕ) :
    r * (a + (j:L) * b) ≤
      (8*δ + (j:L)*(1+r)*b) - r * (8*δ + ((j+1:ℕ):L)*(1+r)*b) := by
  have hr₈ : 8*r ≤ 5 := by
    by_contra! h
    nlinarith only [hroot,h]
  have h₁ : r*a ≤ a := mul_le_of_le_one_left ha (by linarith only [hr₈])
  have h₂ : (8*r)*δ ≤ 5*δ := mul_le_mul_of_nonneg_right hr₈ hd
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [h₁,h₂,hab,congrArg (· * b) hroot,
    congrArg (· * (j:L) * b) hroot]

theorem contract {r : L} (hr : 0 < r) (z B : ℕ → L) (hn : ∀ j, 0 ≤ B j)
    (hp : ∃ j, z (j+1) = z j)
    (hs : ∀ j, |z j + r*z (j+1)| ≤ B j - r*B (j+1)) :
    |z 0| ≤ B 0 := by
  obtain ⟨n,h⟩ := hp
  have ht := hs n
  rw [h, ← one_add_mul, abs_mul, abs_of_pos (by linarith : 0 < 1+r)] at ht
  have hb : |z n| ≤ B n := by
    linarith only [ht,mul_nonneg hr.le (hn (n+1)), mul_nonneg hr.le (abs_nonneg (z n))]
  refine Nat.decreasingInduction (n := n) (motive := fun j _ => |z j| ≤ B j)
    ?_ hb (Nat.zero_le _)
  intro j _ hnext
  have hl := abs_add_le (z j+r*z (j+1)) (-(r*z (j+1)))
  rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos hr] at hl
  linarith only [hl, hs j, mul_le_mul_of_nonneg_left hnext hr.le]

end FibonacciRank


namespace FibonacciRank
open Matrix

variable {L : Type*} [Field L] [LinearOrder L] [IsOrderedRing L]

theorem of_nat_rank_bounds {a b c : ℕ} (h : a ≤ b+c ∧ b ≤ a+c) :
    |(a:L)-(b:L)| ≤ (c:L) := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · rw [add_comm, ← Nat.cast_add]
    exact Nat.cast_le.mpr h.1
  · rw [add_comm, ← Nat.cast_add]
    exact Nat.cast_le.mpr h.2

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I K

/-- Sum of error ranks in the twelve equations. -/
noncomputable def errors (E T U V J K₀ A B C D : M) : ℕ :=
  (E * E - E).rank + (T * E - E * T).rank +
  base_error E U J A B T + base_error (1-E) V K₀ C D (T*E) +
  (T * U - U * T).rank + (T * V - V * T).rank

set_option maxHeartbeats 800000 in
/-- The all-field quantitative inequality with coefficient eight. -/
theorem fibonacci_lower_bound (r : L) (hr : 0 < r) (hroot : r^2+r=1)
    (E T U V J K₀ A B C D : M) :
    |(E.rank:L) - r * (Fintype.card I:L)| ≤ 8 * (errors E T U V J K₀ A B C D:L) := by
  let x (j : ℕ) : L := ((T^j*E).rank : L)
  let y (j : ℕ) : L := ((T^j*(1-E)).rank : L)
  let t (j : ℕ) : L := ((T^j).rank : L)
  let z (j : ℕ) : L := x j - r*t j
  let a := base_error E U J A B T + base_error (1-E) V K₀ C D (T*E) + 2*(E*E-E).rank
  let b := (T*U-U*T).rank + (T*V-V*T).rank + 3*(T*E-E*T).rank
  let δ := errors E T U V J K₀ A B C D
  let bound (j : ℕ) : L := 8*(δ:L) + (j:L)*(1+r)*(b:L)
  have hab : (a:L) + (b:L) ≤ 3*(δ:L) := by
    have h : a + b ≤ 3 * δ := by
      dsimp only [a,b,δ,errors]
      omega
    exact_mod_cast h
  have hb (j : ℕ) : 0 ≤ bound j := by
    unfold bound
    positivity
  have hp : ∃ j, z (j+1) = z j := by
    obtain ⟨j,hx,ht⟩ := plateau T E
    refine ⟨j,?_⟩
    dsimp only [z,x,t]
    rw [hx,ht]
  have hs (j : ℕ) : |z j + r*z (j+1)| ≤ bound j - r*bound (j+1) := by
    have hu := of_nat_rank_bounds (L := L) (comparison T E U J A B T j)
    rw [← pow_succ'] at hu
    have hv := of_nat_rank_bounds (L := L) (comparison₂ T E V K₀ C D j)
    have hd : |x j + y j - t j| ≤
        ((2*((E*E-E).rank + j*(T*E-E*T).rank):ℕ):L) := by
      dsimp only [x,y,t]
      rw [← Nat.cast_add]
      apply of_nat_rank_bounds
      exact ⟨excess_bound T E j, (no_deficit (T^j) E).trans (Nat.le_add_right _ _)⟩
    apply (step hr hroot hu hv hd).trans
    apply le_trans _ (barrier hroot (Nat.cast_nonneg _)
      (Nat.cast_nonneg δ) hab j)
    dsimp only [a,b]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  simpa only [z,x,t,bound,δ,pow_zero,one_mul,rank_one,Nat.cast_zero,
    zero_mul,add_zero] using contract hr z bound hb hp hs

end FibonacciRank
