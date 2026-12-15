import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Connectivity and matrix completion

The two propositions at the beginning follow Garamvölgyi, Jackson, Jordán
and Villányi, §8. The proofs below concern the random order in paper HC.
In particular the estimates for an arbitrary number of fair coins are
exact inequalities over the rationals. The passage from a graph to the
cost inequalities uses a field argument in the paper.
-/

namespace Connectivity23

open Finset

/-- Deleting fewer than k vertices must leave a connected graph. -/
def HighlyConnected {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Fintype.card V ∧ ∀ U : Finset V, U.card < k →
    (G.induce ((U : Set V)ᶜ)).Connected

/-- Use both orientations. The two rows are equal or opposite depending on the sign. -/
noncomputable def signedRows {n d : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n × Fin d → ℝ) (ε : ℝ) :
    Matrix {e : Fin n × Fin n // G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e i ↦ (if i.1 = e.val.1 then p (e.val.2, i.2) else 0) +
    (if i.1 = e.val.2 then ε * p (e.val.1, i.2) else 0)

/-- Conjecture 8.1. Loops may be omitted since extra rows cannot decrease rank. -/
def Conjecture81 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    HighlyConnected k G → ∀ p : Fin n × Fin d → ℝ, AlgebraicIndependent ℚ p →
    d*n ≤ (signedRows G p 1).rank + d^2 ∧ d*n ≤ (signedRows G p (-1)).rank + d^2

abbrev Sides (m n : ℕ) := Fin m ⊕ Fin n

def IsBipartite {m n : ℕ} (G : SimpleGraph (Sides m n)) : Prop :=
  (∀ i j, ¬ G.Adj (.inl i) (.inl j)) ∧ (∀ i j, ¬ G.Adj (.inr i) (.inr j))

/-- The factors attached to the two sides have lengths a,b. The blocks of
columns in the matrix have lengths b,a. -/
noncomputable def bipartiteRows {m n a b : ℕ} (G : SimpleGraph (Sides m n))
    (p : (Fin m × Fin a) ⊕ (Fin n × Fin b) → ℝ) :
    Matrix {e : Fin m × Fin n // G.Adj (.inl e.1) (.inr e.2)}
      ((Fin m × Fin b) ⊕ (Fin n × Fin a)) ℝ :=
  fun e ↦ Sum.elim (fun i ↦ if i.1 = e.val.1 then p (.inr (e.val.2, i.2)) else 0)
    (fun j ↦ if j.1 = e.val.2 then p (.inl (e.val.1, j.2)) else 0)

/-- Conjecture 8.3, including the alternative for complete bipartite graphs. -/
def Conjecture83 : Prop :=
  ∀ (a b m n : ℕ), 0 < a → 0 < b → ∀ G : SimpleGraph (Sides m n), IsBipartite G →
    HighlyConnected (2*a*b) G →
    (∀ i j, G.Adj (.inl i) (.inr j)) ∨
    (a ≤ m ∧ b ≤ n ∧ ∀ p : (Fin m × Fin a) ⊕ (Fin n × Fin b) → ℝ,
      AlgebraicIndependent ℚ p → (bipartiteRows G p).rank + a*b = b*m + a*n)

section SharedVertices

/-- Two different rules of zero cost must save one parameter. If one has
positive cost, its integrality already pays for this saving. -/
theorem two_rules {D x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (dx : D ≤ x) (dy : D ≤ y) (gain : x = 0 → y = 0 → D ≤ -1) :
    D + 1 ≤ x + y := by
  omega

/-- Sum the inequality over ordered pairs of distinct rules. -/
theorem overlap {ι : Type} (s : Finset ι) (A : ι → ℚ) (D : ℚ)
    (hs : 2 ≤ s.card) (gain : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → D + 1 ≤ A i + A j) :
    (s.card : ℚ) * (D + 1) ≤ 2 * ∑ i ∈ s, A i := by
  classical
  have h : (2 : ℚ) ≤ s.card := by exact_mod_cast hs
  have row (i) (hi : i ∈ s) :
      ((s.card : ℚ) - 1) * (D + 1) ≤ ((s.card : ℚ) - 1) * A i +
        ((∑ j ∈ s, A j) - A i) := by
    have hrow := Finset.sum_le_sum (s := s.erase i) (f := fun _ ↦ D + 1)
      (g := fun j ↦ A i + A j) fun j hj ↦
        gain i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    rw [sum_const, sum_add_distrib, sum_const, card_erase_of_mem hi, sum_erase_eq_sub hi,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hrow
    exact hrow
  have total := sum_le_sum row
  rw [sum_const, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum,
      nsmul_eq_mul, nsmul_eq_mul] at total
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < s.card - 1 by linarith)
  linarith only [total]

end SharedVertices

section Coins

/-- Expected value of f after r further independent fair tosses, s heads so far. -/
def coins (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, s => f s
  | r+1, s => (coins f r s + coins f r (s+1)) / 2

def deficit (N c : ℚ) (s : ℕ) := max (N - c * s) 0

lemma deficit_convex (N c : ℚ) (r s : ℕ) :
    2 * coins (deficit N c) r (s+1) ≤
      coins (deficit N c) r s + coins (deficit N c) r (s+2) := by
  induction r generalizing s with
  | zero =>
    simp only [coins, deficit, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rcases le_total 0 (N - c * ((s : ℚ) + 1)) with h | h
    · rw [max_eq_left h]
      linarith [le_max_left (N - c * (s : ℚ)) (0 : ℚ),
        le_max_left (N - c * ((s : ℚ) + 2)) (0 : ℚ)]
    · rw [max_eq_right h]
      linarith [le_max_right (N - c * (s : ℚ)) (0 : ℚ),
        le_max_right (N - c * ((s : ℚ) + 2)) (0 : ℚ)]
  | succ r ih =>
    simp only [coins]
    linarith [ih s, ih (s+1)]

lemma convex_in_tosses (N c : ℚ) (r : ℕ) :
    2 * coins (deficit N c) (r+1) 0 ≤
      coins (deficit N c) r 0 + coins (deficit N c) (r+2) 0 := by
  simp only [coins]
  linarith [deficit_convex N c r 0]

/-- A convex sequence on a finite interval is bounded by its larger endpoint. -/
lemma endpoints (f : ℕ → ℚ) (hc : ∀ j, 2 * f (j+1) ≤ f j + f (j+2))
    (m : ℕ) (h0 : f 0 ≤ 0) (hm : f m ≤ 0) : ∀ r ≤ m, f r ≤ 0 := by
  induction m generalizing f with
  | zero =>
    intro r hr
    rwa [show r = 0 by omega]
  | succ m ih =>
    have h1 : f 1 ≤ 0 := by
      by_contra! h
      have rise (j : ℕ) : 0 < f (j+1) ∧ f j < f (j+1) := by
        induction j with
        | zero => exact ⟨h, lt_of_le_of_lt h0 h⟩
        | succ j prev => constructor <;> linarith [hc j, prev.1, prev.2]
      exact (not_lt_of_ge hm) (rise m).1
    rintro (_|r) hr
    · exact h0
    · exact ih (fun i ↦ f (i+1)) (fun j ↦ hc (j+1)) h1 hm r (by omega)

/-- A rational majorant in place of differentiating an exponential. -/
lemma cube_bound (z : ℕ) : (z : ℚ)^3 ≤ 4 * 2^z := by
  induction z with
  | zero => norm_num
  | succ z ih =>
    by_cases h : z < 5
    · interval_cases z <;> norm_num
    have h5 : (5 : ℚ) ≤ z := by exact_mod_cast Nat.le_of_not_lt h
    have p := pow_le_pow_left₀ (show 0 ≤ (z : ℚ) + 1 by positivity)
      (show (z : ℚ) + 1 ≤ 6 / 5 * z by linarith) 3
    rw [Nat.cast_succ, pow_succ (2 : ℚ)]
    linarith [show 0 ≤ (z : ℚ)^3 by positivity]

lemma pointwise (N s : ℕ) (c : ℚ) (hc : 3/2 ≤ c) :
    deficit N c s ≤ (4/5) * (8/5)^N * (1/2)^s := by
  apply max_le _ (by positivity)
  have hcs : (N : ℚ) - c * s ≤ (N : ℚ) - 3/2 * s := by
    nlinarith [show 0 ≤ (s : ℚ) by positivity]
  apply hcs.trans
  by_cases hs : 3*s ≤ 2*N
  · let z := 2*N - 3*s
    have hz : (z : ℚ) = 2*N - 3*s := by
      unfold z
      rw [Nat.cast_sub hs]
      push_cast
      ring
    have hp : (2 : ℚ)^z * 8^s = 4^N := by
      rw [show (8 : ℚ) = 2^3 by norm_num, show (4 : ℚ) = 2^2 by norm_num,
          ← pow_mul, ← pow_add, ← pow_mul, show z + 3*s = 2*N by omega]
    have hm : (z : ℚ)^3 ≤ (8/5)^3 * ((8/5)^3)^N * (1/8)^s := by
      calc
        _ ≤ 4 * 2^z := cube_bound z
        _ = 4 * 4^N * (1/8)^s := by rw [← hp, div_pow, one_pow]; field_simp
        _ ≤ _ := by
          gcongr
          · norm_num
          · norm_num
    rw [show (N : ℚ) - 3/2*s = z / 2 by linarith]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
    rw [div_pow, mul_pow, mul_pow, pow_right_comm (8/5 : ℚ), pow_right_comm (1/2 : ℚ)]
    norm_num at hm ⊢
    linarith
  · have : (2 : ℚ)*N < 3*s := by exact_mod_cast Nat.lt_of_not_ge hs
    linarith [show (0 : ℚ) ≤ (4/5) * (8/5)^N * (1/2)^s by positivity]

lemma geometric (N : ℕ) (c : ℚ) (hc : 3/2 ≤ c) (r s : ℕ) :
    coins (deficit N c) r s ≤ (4/5) * (8/5)^N * (1/2)^s * (3/4)^r := by
  induction r generalizing s with
  | zero => simpa [coins] using pointwise N s c hc
  | succ r ih =>
    have h := ih (s+1)
    rw [pow_succ] at h
    rw [coins, pow_succ]
    linarith [ih s]

lemma last_large (N : ℕ) (hN : 8 ≤ N) (c : ℚ) (hc : 3/2 ≤ c) :
    coins (deficit N c) (2*N-1) 0 ≤ 1/2 := by
  apply (geometric N c hc _ _).trans
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N h ih =>
    rw [show 2*(N+1)-1 = (2*N-1)+2 by omega, pow_add (3/4 : ℚ), pow_succ (8/5 : ℚ)]
    linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma last_four : coins (deficit 4 (4/3)) 7 0 = 19/48 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma last_six : coins (deficit 6 (3/2)) 11 0 = 117/512 := by decide +kernel

/-- The deficit estimate for every number of preceding vertices. -/
theorem suffix_deficit (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : r < 2*(a*b)) :
    let N := ((a*b : ℕ) : ℚ)
    coins (deficit N (N / (a+b-1))) r 0 ≤ N - r/2 := by
  let m := 2*(a*b)-1
  let N : ℚ := ↑(a*b)
  let c : ℚ := N / (a+b-1)
  have last : coins (deficit N c) m 0 ≤ 1/2 := by
    by_cases h : a*b < 8
    · have ha' : a ≤ 3 := by nlinarith
      have hb' : b ≤ 3 := by nlinarith
      unfold c m N
      interval_cases a <;> interval_cases b
      all_goals first | (exfalso; omega) | (norm_num; linarith [last_four, last_six])
    · apply last_large _ (by omega)
      have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
      have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
      have hp : (8 : ℚ) ≤ (a : ℚ)*b := by exact_mod_cast Nat.le_of_not_lt h
      apply (le_div_iff₀ (by linarith : 0 < (a : ℚ)+b-1)).mpr
      unfold N
      rw [Nat.cast_mul]
      have h₁ : a = 2 ∨ 3 ≤ a := by omega
      have h₂ : b = 2 ∨ 3 ≤ b := by omega
      rcases h₁ with rfl | h₁
      · norm_num at hp ⊢
        linarith
      rcases h₂ with rfl | h₂
      · norm_num at hp ⊢
        linarith
      have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast h₁
      have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast h₂
      nlinarith
  let f (j : ℕ) := coins (deficit N c) j 0 - N + j / 2
  have hc (j : ℕ) : 2 * f (j+1) ≤ f j + f (j+2) := by
    unfold f
    push_cast
    linarith only [convex_in_tosses N c j]
  have h0 : f 0 ≤ 0 := by
    have hN : 0 ≤ N := Nat.cast_nonneg _
    simp [f, coins, deficit, max_eq_left hN]
  have hm : f m ≤ 0 := by
    have hm' : (m : ℚ) = 2*N - 1 := by
      unfold m N
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    unfold f
    rw [hm']
    linarith
  change coins (deficit N c) r 0 ≤ N - r/2
  have e := endpoints f hc m h0 hm r (by unfold m; omega)
  unfold f at e
  linarith

/-- The exact residual parameter count from i and j independent tests
is no larger than the one-dimensional deficit used in the coin estimate. -/
theorem residual_rectangle (a b i j : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((a-i : ℕ) : ℚ) * (b-j : ℕ) ≤
      deficit ((a : ℚ)*b) ((a*b : ℚ) / (a+b-1)) (i+j) := by
  by_cases hi : a ≤ i
  · rw [Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_mul]
    exact le_max_right _ _
  by_cases hj : b ≤ j
  · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, mul_zero]
    exact le_max_right _ _
  apply le_trans _ (le_max_left _ _)
  rw [Nat.cast_sub (by omega : i ≤ a), Nat.cast_sub (by omega : j ≤ b), Nat.cast_add]
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hu : 1 ≤ (a : ℚ) - i := by
    have : (i : ℚ) + 1 ≤ a := by exact_mod_cast Nat.lt_of_not_ge hi
    linarith
  have hv : 1 ≤ (b : ℚ) - j := by
    have : (j : ℚ) + 1 ≤ b := by exact_mod_cast Nat.lt_of_not_ge hj
    linarith
  have h : (0 : ℚ) < (a : ℚ) + b - 1 := by linarith
  have h1 : 0 ≤ (i : ℚ)*b*(b-j-1 : ℚ) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ (j : ℚ)*(a-i : ℚ)*(a-1 : ℚ) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  field_simp
  linarith only [h1,h2]

set_option maxHeartbeats 800000 in
/-- Read the weighted list backwards. Its suffixes become prefixes
and the weights now decrease. This is summation by parts. -/
theorem weighted_half (w A : ℕ → ℚ) (m : ℕ)
    (hpos : 0 ≤ w m) (hw : ∀ j < m, w (j+1) ≤ w j)
    (h : ∀ r ≤ m, ∑ j ∈ range r, A j ≤ (r : ℚ) / 2) :
    (∑ j ∈ range m, w j * A j) ≤ (∑ j ∈ range m, w j) / 2 := by
  let f (j : ℕ) := A j - 1/2
  have nonpos (r) (hr : r ≤ m) : ∑ j ∈ range r, f j ≤ 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith [h r hr]
  have bound (r) (hr : r ≤ m) : ∑ j ∈ range r, w j * f j ≤
      w r * ∑ j ∈ range r, f j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, sum_range_succ]
      calc
        _ ≤ w r * (∑ j ∈ range r, f j) + w r * f r :=
          add_le_add (ih (by omega)) le_rfl
        _ = w r * (∑ j ∈ range (r+1), f j) := by rw [sum_range_succ, mul_add]
        _ ≤ w (r+1) * (∑ j ∈ range (r+1), f j) :=
          mul_le_mul_of_nonpos_right (hw r hr) (nonpos _ hr)
        _ = _ := by rw [sum_range_succ]
  have last := (bound m le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos hpos (nonpos m le_rfl))
  simp only [f, mul_sub, sum_sub_distrib, ← sum_mul] at last
  linarith

end Coins

section Delay

/-- Delaying one side makes both middle-vertex costs nonpositive. -/
theorem delay (a b : ℚ) (ha : 2 ≤ a) (hb : a ≤ b) :
    let δ := 1/(2*a) - (a+1)/(4*a*b)
    let k := 2*a*b
    0 ≤ δ ∧ δ < 1/2 ∧
    a*δ + (1-2*δ) * (a*(a+1)/(2*k)) ≤ 1/2 ∧
    b*(b+1)/(2*k) - b*δ + (k-1)/2 * δ^2 + δ ≤ 7/16 := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  let δ := 1/(2*a) - (a+1)/(4*a*b)
  let k := 2*a*b
  have hδ : 0 ≤ δ := by
    unfold δ
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  refine ⟨hδ, ?_, ?_, ?_⟩
  · have x : 1/(2*a) ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have y : 0 < (a+1)/(4*a*b) := by positivity
    linarith
  · have h : a*δ + a*(a+1)/(2*k) = 1/2 := by unfold k δ; field_simp; ring
    have g : 0 ≤ 2*δ * (a*(a+1)/(2*k)) := by unfold k; positivity
    change a*δ + (1-2*δ) * (a*(a+1)/(2*k)) ≤ 1/2
    linarith
  · change b*(b+1)/(2*k) - b*δ + (k-1)/2 * δ^2 + δ ≤ 7/16
    have identity : b*(b+1)/(2*k) - b*δ + (k-1)/2 * δ^2 + δ =
        3/(4*a) + (a+1)*(a-3)/(16*a*b) - δ^2/2 := by unfold k δ; field_simp; ring
    have h1 : 3/(4*a) ≤ 3/8 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : (a+1)*(a-3)/(16*a*b) ≤ 1/16 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [identity]
    linarith [sq_nonneg δ]

end Delay

end Connectivity23
