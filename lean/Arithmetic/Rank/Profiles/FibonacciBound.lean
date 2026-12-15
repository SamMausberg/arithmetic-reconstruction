import Arithmetic.Rank.Profiles.FibonacciOverlap
import Arithmetic.Rank.Profiles.Fibonacci

/-!
A signed estimate for the Fibonacci recurrence. The overlap has only
one sign. Keeping that sign through two consecutive levels gives the
coefficient four. The proof stops at the first common rank plateau.
-/
namespace FibonacciRank
open Matrix

variable {L : Type*} [Field L] [LinearOrder L] [IsOrderedRing L]

private theorem paired {r : L} (hr : 0 < r) (z U V : ℕ → L)
    (hn : ∀ j, 0 ≤ U j ∧ 0 ≤ V j) (hp : ∃ j, z (j+1) = z j)
    (hs : ∀ j, z j + r*z (j+1) ≤ U j - r*V (j+1) ∧
                -(z j + r*z (j+1)) ≤ V j - r*U (j+1)) :
    z 0 ≤ U 0 ∧ -z 0 ≤ V 0 := by
  obtain ⟨n,h⟩ := hp
  obtain ⟨hu,hv⟩ := hs n
  rw [h] at hu hv
  have hb : z n ≤ U n ∧ -z n ≤ V n := by
    rcases le_total (z n) 0 with hz|hz
    · refine ⟨hz.trans (hn n).1, ?_⟩
      linarith only [hv,mul_nonneg hr.le (hn (n+1)).1,mul_nonpos_of_nonneg_of_nonpos hr.le hz]
    · refine ⟨?_,(neg_nonpos.mpr hz).trans (hn n).2⟩
      linarith only [hu,mul_nonneg hr.le (hn (n+1)).2,mul_nonneg hr.le hz]
  refine Nat.decreasingInduction (n := n)
    (motive := fun j _ => z j ≤ U j ∧ -z j ≤ V j) ?_ hb (Nat.zero_le _)
  intro j _ hnext
  constructor
  · linarith only [(hs j).1, mul_le_mul_of_nonneg_left hnext.2 hr.le]
  · linarith only [(hs j).2, mul_le_mul_of_nonneg_left hnext.1 hr.le]

/-- Bound a recurrence with an unsigned error and a nonnegative overlap.
The commutation error f contributes at each stage to both terms. -/
theorem signed_recurrence {r a b e f : L} (hr : 0 < r) (hroot : r^2+r=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (z : ℕ → L) (hp : ∃ j, z (j+1) = z j)
    (hs : ∀ j : ℕ, let w := r*(a+(j:L)*(b+f));
               -w ≤ z j + r*z (j+1) ∧ z j + r*z (j+1) ≤ w + r*(e+(j:L)*f)) :
    |z 0| ≤ 2*a + 3*b + e + 4*f := by
  let H (j : ℕ) := (1+r)*a + (2+r)*(b+f) + (j:L)*(1+r)*(b+f)
  let U (j : ℕ) := H j + e + (2*r+(j:L))*f
  let V (j : ℕ) := H j + r*e + (1+r^2+(j:L)*r)*f
  have hn (j : ℕ) : 0 ≤ U j ∧ 0 ≤ V j := by
    dsimp only [U,V,H]
    constructor <;> positivity
  have hu (j : ℕ) : U j - r*V (j+1) =
      r*(a+(j:L)*(b+f)) + r*(e+(j:L)*f) := by
    simp only [U,V,H,Nat.cast_add,Nat.cast_one]
    linarith only [congrArg (· * a) hroot,congrArg (· * b) hroot,
      congrArg (· * e) hroot,congrArg (· * f) hroot,congrArg (· * r * f) hroot,
      congrArg (· * (j:L) * b) hroot,congrArg (· * (j:L) * f) hroot]
  have hv (j : ℕ) : V j - r*U (j+1) = r*(a+(j:L)*(b+f)) := by
    simp only [U,V,H,Nat.cast_add,Nat.cast_one]
    linarith only [congrArg (· * a) hroot,congrArg (· * b) hroot,
      congrArg (· * f) hroot,congrArg (· * (j:L) * b) hroot,
      congrArg (· * (j:L) * f) hroot]
  have h := paired hr z U V hn hp (by
    intro j
    rw [hu,hv]
    exact ⟨(hs j).2,neg_le.mpr (hs j).1⟩)
  have hr1 : r ≤ 1 := by linarith only [hroot,sq_nonneg r]
  have hr2 : 3*r ≤ 2 := by nlinarith only [hroot]
  simp only [U,V,H,Nat.cast_zero,zero_mul,add_zero] at h
  rw [abs_le]
  constructor
  · linarith only [h.2,congrArg (· * f) hroot, mul_le_mul_of_nonneg_right hr1 ha,
      mul_le_mul_of_nonneg_right hr1 hb, mul_le_mul_of_nonneg_right hr1 he]
  · linarith only [h.1, mul_le_mul_of_nonneg_right hr1 ha,
      mul_le_mul_of_nonneg_right hr1 hb, mul_le_mul_of_nonneg_right hr2 hf]

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I K

theorem split_error (T E : M) (j : ℕ) :
    (T^j*E).rank + (T^j*(1-E)).rank ≤
      (T^j).rank + (E*E-E).rank + j*(T*E-E*T).rank := by
  have h := overlap (T^j) E 0
  simp only [zero_mul,rank_zero,add_zero] at h
  exact h.trans (Nat.add_le_add_left (comm_bound T E j) _)

/-- Number of rows lost in the weighted polynomial objective. -/
noncomputable def weighted (E T U V J K₀ A B C D : M) : ℕ :=
  2 * (base_error E U J A B T + base_error (1-E) V K₀ C D (T*E)) +
  3 * ((T*U-U*T).rank + (T*V-V*T).rank) +
  (E*E-E).rank + 4*(T*E-E*T).rank

theorem weighted_le (E T U V J K₀ A B C D : M) :
    weighted E T U V J K₀ A B C D ≤ 4*errors E T U V J K₀ A B C D := by
  unfold weighted errors
  omega

set_option maxHeartbeats 1100000 in
theorem weighted_bound (r : L) (hr : 0 < r) (hroot : r^2+r=1)
    (E T U V J K₀ A B C D : M) :
    |(E.rank:L) - r * (Fintype.card I:L)| ≤ (weighted E T U V J K₀ A B C D:L) := by
  let x (j : ℕ) : L := ((T^j*E).rank : L)
  let y (j : ℕ) : L := ((T^j*(1-E)).rank : L)
  let t (j : ℕ) : L := ((T^j).rank : L)
  let z (j : ℕ) : L := x j - r*t j
  let a := base_error E U J A B T + base_error (1-E) V K₀ C D (T*E)
  let b := (T*U-U*T).rank + (T*V-V*T).rank
  let e := (E*E-E).rank
  let f := (T*E-E*T).rank
  have hp : ∃ j, z (j+1) = z j := by
    obtain ⟨j,hx,ht⟩ := plateau T E
    exact ⟨j,by dsimp only [z,x,t]; rw [hx,ht]⟩
  have h := signed_recurrence hr hroot (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    (Nat.cast_nonneg e) (Nat.cast_nonneg f) z hp (by
      intro j
      have hu := of_nat_rank_bounds (L := L) (comparison T E U J A B T j)
      rw [← pow_succ'] at hu
      have hv := of_nat_rank_bounds (L := L) (comparison₂ T E V K₀ C D j)
      let q := x j + y j
      have hz : |(x j - r*q) + r*z (j+1)| ≤ r*((a:L)+(j:L)*((b:L)+(f:L))) := by
        have hq : |x j + y j - q| ≤ 0 := by simp [q]
        apply (step hr hroot hu hv hq).trans
        simp only [a,b,f,Nat.cast_add,Nat.cast_mul]
        exact le_of_eq (by ring)
      have hlo : t j ≤ q := by
        dsimp only [q,x,y,t]
        exact_mod_cast no_deficit (T^j) E
      have hhi : q ≤ t j + (e:L) + (j:L)*(f:L) := by
        dsimp only [q,x,y,t,e,f]
        exact_mod_cast split_error T E j
      dsimp only [z] at hz ⊢
      constructor
      · linarith only [(abs_le.mp hz).1, mul_le_mul_of_nonneg_left hlo hr.le]
      · linarith only [(abs_le.mp hz).2, mul_le_mul_of_nonneg_left hhi hr.le])
  simp only [z,x,t,pow_zero,one_mul,rank_one] at h
  simpa only [weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,a,b,e,f] using h

/-- An unweighted estimate for a system with twelve equations. -/
theorem four_errors (r : L) (hr : 0 < r) (hroot : r^2+r=1)
    (E T U V J K₀ A B C D : M) :
    |(E.rank:L) - r * (Fintype.card I:L)| ≤ 4 * (errors E T U V J K₀ A B C D:L) := by
  apply (weighted_bound r hr hroot E T U V J K₀ A B C D).trans
  exact_mod_cast weighted_le E T U V J K₀ A B C D

end FibonacciRank
