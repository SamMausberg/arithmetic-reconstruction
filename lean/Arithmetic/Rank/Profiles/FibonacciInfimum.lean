import Arithmetic.Rank.Profiles.FibonacciUpper

/-!
The normalized rank objective has an irrational, unattained infimum over
every coefficient field. The hypotheses on the auxiliary ordered field L
are satisfied by the reals and r = (√5 - 1)/2.
-/

namespace FibonacciRank

variable {L : Type*} [Field L] [LinearOrder L] [IsOrderedRing L]

/-- Infinite descent on a hypothetical denominator. -/
theorem root_irrational {r : L} (hr : 0 < r) (hroot : r^2+r=1)
    (n : ℕ) (hn : 0 < n) (a : ℕ) : (a:L) ≠ r * (n:L) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    intro ha
    have h₁ : r < 1 := by linarith only [hroot, sq_pos_of_pos hr]
    have hn' : (0:L) < (n:L) := Nat.cast_pos.mpr hn
    have ha' : 0 < a := Nat.cast_pos (α := L) |>.mp (ha.symm ▸ mul_pos hr hn')
    have han : a < n := (Nat.cast_lt (α := L)).mp
      (ha.symm ▸ mul_lt_of_lt_one_left hn' h₁)
    apply ih a han ha' (n-a)
    rw [Nat.cast_sub han.le,ha]
    linarith only [congrArg (· * (n:L)) hroot]

variable (K : Type*) [Field K]

/-- All positive-size normalized costs, without taking any closure. -/
def costs (K L : Type*) [Field K] [Field L] : Set L :=
  {v | ∃ n : ℕ, 0 < n ∧ ∃ E T U V J K₀ A B C D : Matrix (Fin n) (Fin n) K,
    v = ((E.rank + 8 * errors E T U V J K₀ A B C D : ℕ) : L) / (n:L)}

theorem strict_lower_bound {r : L} (hr : 0 < r) (hroot : r^2+r=1)
    {v : L} (hv : v ∈ costs K L) : r < v := by
  obtain ⟨n,hn,E,T,U,V,J,K₀,A,B,C,D,rfl⟩ := hv
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn)]
  apply lt_of_le_of_ne _ (Ne.symm (root_irrational hr hroot n hn _))
  have h := (abs_le.mp (fibonacci_lower_bound r hr hroot E T U V J K₀ A B C D)).1
  rw [Fintype.card_fin] at h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h]

theorem approach (arch : ∀ x : L, ∃ n : ℕ, x < (n:L))
    {r : L} (hr : 0 < r) (hroot : r^2+r=1)
    {v : L} (hv : r < v) : ∃ w ∈ costs K L, w < v := by
  obtain ⟨N,hN⟩ := arch (16/(v-r))
  obtain ⟨n,hn,E,T,U,V,J,K₀,A,B,C,D,he⟩ := fibonacci_witness K N
  have hn' : 0 < n := (Nat.zero_le _).trans_lt hn
  let a := E.rank + 8 * errors E T U V J K₀ A B C D
  refine ⟨(a:L)/(n:L), ⟨n,hn',E,T,U,V,J,K₀,A,B,C,D,rfl⟩, ?_⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hn')]
  have h := (abs_le.mp (fibonacci_lower_bound r hr hroot E T U V J K₀ A B C D)).2
  rw [Fintype.card_fin] at h
  have hnL : 16 < (n:L)*(v-r) :=
    (div_lt_iff₀ (sub_pos.mpr hv)).mp (hN.trans (Nat.cast_lt.mpr hn))
  have heL : (errors E T U V J K₀ A B C D:L) ≤ 1 := by exact_mod_cast he
  unfold a
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,hnL,heL]

/-- For every field K, the positive root r is the infimum and is not attained.
The Archimedean hypothesis is made explicit on the separate ordered field L. -/
theorem fibonacci_infimum (arch : ∀ x : L, ∃ n : ℕ, x < (n:L))
    (r : L) (hr : 0 < r) (hroot : r^2+r=1) :
    IsGLB (costs K L) r ∧ r ∉ costs K L := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    exact (strict_lower_bound K hr hroot hv).le
  · intro v hv
    by_contra! h
    obtain ⟨w,hw,hwv⟩ := approach K arch hr hroot h
    exact (hv hw).not_gt hwv
  · intro hm
    exact (lt_irrefl _) (strict_lower_bound K hr hroot hm)

end FibonacciRank
