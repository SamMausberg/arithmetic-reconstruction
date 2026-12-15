import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
Rank estimates for the approximate Fibonacci equations over an arbitrary field.
This file uses only a finite-rank argument. The next file handles the contraction.
-/

namespace FibonacciRank
open Matrix Module

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I K

omit [DecidableEq I] in
theorem sum_le (X Y : M) : (X + Y).rank ≤ X.rank + Y.rank := by
  have h : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro v ⟨w,rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.mem_sup.mpr ⟨_, ⟨w,rfl⟩, _, ⟨w,rfl⟩, rfl⟩
  refine (Submodule.finrank_mono h).trans ?_
  unfold Matrix.rank
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

omit [DecidableEq I] in
theorem diff_le (X Y : M) : X.rank ≤ Y.rank + (X - Y).rank := by
  have h := sum_le Y (X - Y)
  rwa [add_sub_cancel] at h

omit [DecidableEq I] in
theorem neg (X : M) : (-X).rank = X.rank := by
  have h (A : M) : (-A).rank ≤ A.rank := by
    classical
    simpa using rank_mul_le_right (-1 : M) A
  exact le_antisymm (h _) (by simpa using h (-X))

omit [DecidableEq I] in
theorem diff_symm (X Y : M) : (X-Y).rank = (Y-X).rank := by
  simpa using neg (Y-X)

/-- The two images have only a small intersection when the coordinate
projections are approximately complementary on them. -/
theorem excess (P E : M) :
    (P*E).rank + (P*(1-E)).rank ≤
      P.rank + ((1-E)*(P*E)).rank + (E*(P*(1-E))).rank := by
  let F : M := 1-E
  have hsum : LinearMap.range (P*E).mulVecLin ⊔
      LinearMap.range (P*F).mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    exact sup_le (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  have hint : LinearMap.range (P*E).mulVecLin ⊓ LinearMap.range (P*F).mulVecLin ≤
      LinearMap.range (F*(P*E)).mulVecLin ⊔ LinearMap.range (E*(P*F)).mulVecLin := by
    intro v hv
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Submodule.mem_inf.mp hv
    apply Submodule.mem_sup.mpr
    refine ⟨F.mulVecLin v, ⟨a, ?_⟩, E.mulVecLin v, ⟨b, ?_⟩, ?_⟩
    · rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, ha]
    · rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hb]
    · rw [← LinearMap.add_apply, ← Matrix.mulVecLin_add]
      simp [F]
  have h₁ := Submodule.finrank_mono hsum
  have h₂ := Submodule.finrank_mono hint
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (F*(P*E)).mulVecLin) (LinearMap.range (E*(P*F)).mulVecLin)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (P*E).mulVecLin) (LinearMap.range (P*F).mulVecLin)
  change (P*E).rank + (P*F).rank ≤ P.rank + (F*(P*E)).rank + (E*(P*F)).rank
  unfold Matrix.rank
  omega

theorem comm_bound (T X : M) (j : ℕ) :
    (T^j*X - X*T^j).rank ≤ j * (T*X - X*T).rank := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    rw [show T^j*T*X - X*(T^j*T) =
      (T^j*X - X*T^j)*T + T^j*(T*X-X*T) by noncomm_ring]
    exact (sum_le _ _).trans (Nat.add_le_add ((rank_mul_le_left _ _).trans ih)
      (rank_mul_le_right _ _))

theorem excess_bound (T E : M) (j : ℕ) :
    (T^j * E).rank + (T^j * (1-E)).rank ≤
      (T^j).rank + 2 * ((E*E-E).rank + j * (T*E-E*T).rank) := by
  have h (X : M) :
      ((1-X)*(T^j*X)).rank ≤ (X*X-X).rank + j * (T*X-X*T).rank := by
    rw [show (1-X)*(T^j*X) = -(X*X-X)*T^j + (1-X)*(T^j*X-X*T^j) by noncomm_ring]
    apply (sum_le _ _).trans
    apply Nat.add_le_add
    · simpa only [neg] using rank_mul_le_left (-(X*X-X)) (T^j)
    · exact (rank_mul_le_right _ _).trans (comm_bound T X j)
  have h₂ := h (1-E)
  rw [sub_sub_cancel, show (1-E)*(1-E)-(1-E) = E*E-E by noncomm_ring,
    show T*(1-E)-(1-E)*T = -(T*E-E*T) by noncomm_ring, neg] at h₂
  have h₁ := h E
  have h₃ := excess (T^j) E
  omega

theorem no_deficit (P E : M) :
    P.rank ≤ (P*E).rank + (P*(1-E)).rank := by
  have h := sum_le (P*E) (P*(1-E))
  rwa [show P*E + P*(1-E) = P by noncomm_ring] at h
end FibonacciRank


namespace FibonacciRank
open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I K

/- Rank distance to a pair of factorizations controls the two ranks. -/
omit [DecidableEq I] in
theorem pair_bound (P E U J : M) :
    (P*E).rank ≤ (P*U).rank + (U*J-E).rank := by
  have hz := diff_le (P*E) (P*U*J)
  rw [diff_symm, mul_assoc P U, ← mul_sub] at hz
  have h := rank_mul_le_right P (U*J-E)
  have h₂ := rank_mul_le_left (P*U) J
  rw [mul_assoc] at h₂
  omega

omit [DecidableEq I] in
theorem pair_bound' (P E U A : M) :
    (U*P).rank ≤ (E*P).rank + (U-A*E).rank := by
  have hz := diff_le (U*P) (A*E*P)
  rw [← sub_mul] at hz
  have h := rank_mul_le_left (U-A*E) P
  have h₂ := rank_mul_le_right A (E*P)
  rw [← mul_assoc] at h₂
  omega

noncomputable def base_error (E U J A B R : M) :=
  (E*U-U).rank + (U*J-E).rank + (U-A*R).rank + (B*U-R).rank

theorem comparison (T E U J A B R : M) (j : ℕ) :
    let d := base_error E U J A B R + j*(T*U-U*T).rank
    (T^j*E).rank ≤ (R*T^j).rank + d ∧
    (R*T^j).rank ≤ (T^j*E).rank + d := by
  have h₁ := pair_bound (T^j) E U J
  have h₂ := pair_bound (T^j) U E U
  have h₃ := diff_le (T^j*U) (U*T^j)
  have h₄ := diff_le (U*T^j) (T^j*U)
  rw [diff_symm] at h₄
  have h₅ := comm_bound T U j
  have h₆ := pair_bound' (T^j) R U A
  have h₇ := pair_bound' (T^j) U R B
  rw [diff_symm] at h₇
  dsimp only [base_error]
  omega

theorem comparison₂ (T E V K₀ C D : M) (j : ℕ) :
    let d := base_error (1-E) V K₀ C D (T*E) + j*((T*V-V*T).rank + (T*E-E*T).rank)
    (T^j*(1-E)).rank ≤ (T^(j+1)*E).rank + d ∧
    (T^(j+1)*E).rank ≤ (T^j*(1-E)).rank + d := by
  have h₁ := comparison T (1-E) V K₀ C D (T*E) j
  have h₂ := diff_le (T^(j+1)*E) (T*E*T^j)
  have h₃ := diff_le (T*E*T^j) (T^(j+1)*E)
  rw [diff_symm] at h₃
  have h₄ : (T^(j+1)*E - T*E*T^j).rank ≤ j * (T*E-E*T).rank := by
    rw [pow_succ', show T*T^j*E - T*E*T^j = T*(T^j*E-E*T^j) by noncomm_ring]
    exact (rank_mul_le_right _ _).trans (comm_bound T E j)
  dsimp only at h₁ ⊢
  rw [Nat.mul_add]
  omega

theorem plateau (T E : M) :
    ∃ j : ℕ, (T^(j+1)*E).rank = (T^j*E).rank ∧ (T^(j+1)).rank = (T^j).rank := by
  classical
  let f (j : ℕ) := (T^j*E).rank + (T^j).rank
  have h : ∃ k, ∃ j, f j = k := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec h
  have hmin : f j ≤ f (j+1) := hj ▸ Nat.find_min' h ⟨j+1,rfl⟩
  unfold f at hmin
  rw [pow_succ', mul_assoc] at hmin
  refine ⟨j, ?_⟩
  rw [pow_succ', mul_assoc]
  have h₁ := rank_mul_le_right T (T^j*E)
  have h₂ := rank_mul_le_right T (T^j)
  omega
end FibonacciRank
