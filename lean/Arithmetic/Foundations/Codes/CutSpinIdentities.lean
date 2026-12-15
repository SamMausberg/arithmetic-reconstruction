import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Finite identities for cut enumerators

The spins are Boolean. We verify the elementary tables of the reduction,
including that closure under the one-edge construction gives a negative
unary weight. The size analysis and the univariate Waring argument are
in the accompanying paper.
-/

namespace CutSpinIdentities

open Finset Polynomial
noncomputable section
open scoped Classical

variable {K : Type} [Field K]

/-- On an edge with factor w, like spins contribute one. -/
def edge (w : K) (x y : Bool) : K := if x = y then 1 else w

/-- The distinguished vertex is the first vertex, with spin false.
Ordered pairs with i < j list each unordered edge exactly once.
Subtraction removes the empty cut. -/
def cut {n : ℕ} (d : ℕ) (X : Fin (n + 1) → Fin (n + 1) → K) : K :=
  (∑ x : Fin n → Bool, ∏ i, ∏ j : Fin (n+1),
    if i < j then edge ((X i j)^d) (Fin.cons (α := fun _ => Bool) false x i) (Fin.cons (α := fun _ => Bool) false x j) else 1) - 1

def star (w : K) (x y : Bool) : K :=
  ∑ z : Bool, edge w x z * edge w y z * edge (-(w^2)) false z

theorem starEntries (w : K) (x y : Bool) :
    star w x y = if x && y then 0 else
      if x = y then 1 - w^4 else w * (1 - w^2) := by
  cases x <;> cases y <;> simp [star, edge] <;> ring

variable [Fintype K]

/-- Every nonzero star entry becomes one, including in characteristic two. -/
theorem nandFromStar (w : K) (hw : w ≠ 0) (h₂ : w^2 ≠ 1) (h₄ : w^4 ≠ 1)
    (x y : Bool) :
    (star w x y)^(Fintype.card K - 1) = if x && y then 0 else 1 := by
  rw [starEntries]
  split
  · exact zero_pow (by have := Fintype.one_lt_card (α := K); omega)
  · apply FiniteField.pow_card_sub_one_eq_one
    split
    · exact sub_ne_zero.mpr (Ne.symm h₄)
    · exact mul_ne_zero hw (sub_ne_zero.mpr (Ne.symm h₂))

omit [Fintype K] in
/-- Taking both choices of the auxiliary bit imposes a positive clause. -/
theorem orFromNand {ι : Type} (s : Finset ι) (x : ι → Bool) :
    (∑ z : Bool, edge (-1 : K) false z *
        ∏ i ∈ s, if z && x i then (0 : K) else 1) =
      if ∃ i ∈ s, x i = true then 1 else 0 := by
  rw [Fintype.sum_bool]
  by_cases e : ∃ i ∈ s, x i = true
  · obtain ⟨i, hi, hxi⟩ := e
    have h : (∏ j ∈ s, if x j then (0 : K) else 1) = 0 :=
      prod_eq_zero hi (by simp [hxi])
    simp [edge, h, show ∃ i ∈ s, x i = true from ⟨i, hi, hxi⟩]
  · have h : (∏ j ∈ s, if x j then (0 : K) else 1) = 1 := by
      apply prod_eq_one
      intro j hj
      exact if_neg (fun hx => e ⟨j, hj, hx⟩)
    simp [edge, e, h]

/-! ## The negative unary weight -/

private theorem subgroupSizeNonzero (U : Subgroup Kˣ) :
    (Fintype.card U : K) ≠ 0 := by
  have h := U.card_subgroup_dvd_card
  rw [Nat.card_units, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  obtain ⟨m, hm⟩ := h
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  have eq : (Fintype.card U : K) * m = -1 := by
    rw [← Nat.cast_mul, ← hm, Nat.cast_sub hpos, FiniteField.cast_card_eq_zero]
    simp
  intro e
  rw [e, zero_mul] at eq
  exact one_ne_zero (neg_eq_zero.mp eq.symm)

private theorem subgroupPower (U : Subgroup Kˣ) (x : U) :
    ((x.val : K)^Fintype.card U) = 1 := by
  have h := congrArg (fun y : U => (y.val : K)) (pow_card_eq_one (x := x))
  rw [← Units.val_pow_eq_pow_val]
  exact h

/-- If U contains a ratio a with a² ≠ 1 and is closed under summing
a new terminal joined by a, then U contains the sign ratio. -/
theorem negativeUnary (U : Subgroup Kˣ) (a : U) (ha : (a.val : K)^2 ≠ 1)
    (join : ∀ t : U, 1 + (a.val : K) * t.val ≠ 0 → (t.val : K) + a.val ≠ 0 →
      ∃ y : U, (y.val : K) * (1 + (a.val : K) * t.val) = (t.val : K) + a.val) :
    (-1 : Kˣ) ∈ U := by
  by_contra noSign
  let w := (a.val : K)
  let m := Fintype.card U
  have hw : w^m = 1 := subgroupPower U a
  let p : K[X] := (X + C w)^m - (1 + C w * X)^m
  -- Zero supplies one extra root, so a weak bound on degree suffices.
  let f : Option U → K := fun t => Option.elim t 0 (fun u => u.val)
  have inj : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact False.elim ((Units.ne_zero _) hxy.symm)
    · exact False.elim ((Units.ne_zero _) hxy)
    · exact congrArg some (Subtype.ext (Units.ext hxy))
  have roots : ∀ t, eval (f t) p = 0 := by
    rintro (_ | t)
    · simp [p, f, hw]
    · let v := (t.val : K)
      have den : 1 + w * v ≠ 0 := by
        intro e
        have h : a.val * t.val = -1 := by
          apply Units.ext
          change w * v = -(1 : K)
          linear_combination e
        exact noSign (h ▸ U.mul_mem a.property t.property)
      have num : v + w ≠ 0 := by
        intro e
        have h : t.val = (-1 : Kˣ) * a.val := by
          apply Units.ext
          change v = -(1 : K) * w
          linear_combination e
        exact noSign (by
          have mem := U.mul_mem t.property (U.inv_mem a.property)
          rw [h, mul_assoc, mul_inv_cancel, mul_one] at mem
          exact mem)
      obtain ⟨y, hy⟩ := join t den num
      have eq : (v + w)^m = (1 + w * v)^m := by
        change (y.val : K) * (1 + w * v) = v + w at hy
        rw [← hy, mul_pow, show (y.val : K)^m = 1 from subgroupPower U y, one_mul]
      simpa [f, p, v] using sub_eq_zero.mpr eq
  have deg : p.natDegree ≤ m := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_pow_le.trans (by simp))
    · have h : (1 + C w * X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      exact natDegree_pow_le.trans ((Nat.mul_le_mul_left m h).trans (by simp))
  have hp : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj roots
    (by rw [Fintype.card_option]; exact Nat.lt_succ_of_le deg)
  -- Differentiating at zero gives m(w^(m−1) − w) = 0.
  have deriv := congrArg (fun r : K[X] => eval 0 (derivative r)) hp
  simp [p, derivative_pow] at deriv
  have hpos : 1 ≤ m := Fintype.card_pos
  have mp : (m : K) ≠ 0 := subgroupSizeNonzero U
  have e : w^(m-1) = w := by
    apply mul_left_cancel₀ mp
    exact sub_eq_zero.mp deriv
  apply ha
  change w^2 = 1
  calc
    w^2 = w^(m-1) * w := by rw [e, sq]
    _ = w^m := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    _ = 1 := hw


/-! ## Eliminating a bit in a quadratic phase -/

omit [Fintype K] in
/-- For odd c the coefficient u = i^c satisfies u² = -1.
The factor (-u)^L is i^(-cL) for a parity L. -/
theorem oddPhase (u : K) (h : u^2 = -1) (L : Bool) :
    1 + u * (if L then -1 else 1) =
      (1 + u) * (if L then -u else 1) := by
  cases L
  · simp
  · simp
    linear_combination h

omit [Fintype K] in
theorem evenPhase (B L : Bool) :
    1 + (if B then (-1 : K) else 1) * (if L then -1 else 1) =
      if B = L then 2 else 0 := by
  cases B <;> cases L <;> norm_num

/-- Adjoining a bit uses a quadratic correction. -/
theorem xorPhase (x y : Bool) :
    ((x ^^ y).toNat : ZMod 4) =
      x.toNat + (y.toNat : ZMod 4) - 2 * x.toNat * y.toNat := by
  cases x <;> cases y <;> decide

/-! ## A vertex weight is paid only once -/

omit [Fintype K] in
theorem sumAvailability (w : K) (visits : ℕ) :
    (∑ enabled : Bool, (if enabled then w else 1-w) *
         (if enabled then (1 : K) else 0)^visits) =
      if visits = 0 then 1 else w := by
  cases visits <;> simp

/-- Choose the total coefficient of a to be -a⁻¹, as
the order of the unit group has value -1 in K. -/
theorem filterMoment (k : ℕ) (hk : 0 < k) :
    (∑ a : Kˣ, -(a : K)⁻¹ * a^k) =
      if Fintype.card K - 1 ∣ k-1 then 1 else 0 := by
  have term (a : Kˣ) : -(a : K)⁻¹ * a^k = -(a : K)^(k-1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hm, Nat.succ_sub_one, pow_succ', neg_mul, inv_mul_cancel_left₀ a.ne_zero]
  simp_rw [term]
  rw [sum_neg_distrib, FiniteField.sum_pow_units]
  split <;> simp

/-- The root and both outgoing edges use the same test. -/
theorem uniqueOutgoing (m i j : ℕ) (hm : 1 < m)
    (hi : i = 0 ∨ m ∣ i-1) (hj : j = 0 ∨ m ∣ j-1)
    (hpos : 0 < i+j) (h : m ∣ (i+j)-1) :
    (i = 0 ∧ 0 < j) ∨ (0 < i ∧ j = 0) := by
  by_cases ei : i = 0
  · omega
  by_cases ej : j = 0
  · omega
  have h₁ := Nat.dvd_sub h (Nat.dvd_add (hi.resolve_left ei) (hj.resolve_left ej))
  rw [show i+j-1 - ((i-1)+(j-1)) = 1 by omega] at h₁
  exact False.elim (by have := Nat.dvd_one.mp h₁; omega)

/-- Extra turns of a long cycle pad the graph order while preserving
the unpadded length. The number of padding turns is forced as well. -/
theorem lengthPadding (L T P turns : ℕ) (short : L ≤ T) (long : T < P)
    (eq : L + turns * P = T + 2 * P) :
    L = T ∧ turns = 2 := by
  have h : L % P = T % P := by
    simpa using congrArg (fun n => n % P) eq
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt short long), Nat.mod_eq_of_lt long] at h
  subst L
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < P) (Nat.add_left_cancel eq)⟩

end
end CutSpinIdentities
