import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Basic

/-!
# Matching the orders in a cycle of subspaces

The input is the pair of multiplicity lists (t,u) in ED, §5.
A supply of order b is available first at order b+2.
'Schedule' records cumulative matches.  The tower of eligible sets is
nested, so a schedule needs only the bound on stock and the bounds on
successive increments.  We prove the greedy rule, the prefix maximum
formula and the effect of the extra common directions. The last theorem
checks the iterates of the vector used to match two nilpotent chains.

The geometric lower bound via lifted relations, identification of the
orders by the cycle decomposition, and resulting rank-one factorization
are proved in the paper.
-/
namespace Cycle21

def total (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => total v h + v (h+1)

theorem total_mono (v : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    total v i ≤ total v j := by
  induction j with
  | zero => have : i = 0 := by omega
            exact this ▸ Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    · have h' := ih (by omega)
      rw [total]
      omega

def stock (u : ℕ → ℕ) (h : ℕ) : ℕ := total u (h-2)

def Schedule (t u x : ℕ → ℕ) : Prop :=
  x 0 = 0 ∧
  (∀ h, x h ≤ x (h+1) ∧ x (h+1) ≤ x h + t (h+1)) ∧
  ∀ h, x h ≤ stock u h

def greedy (t u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => min (greedy t u h + t (h+1)) (stock u (h+1))

theorem stock_bound (t u : ℕ → ℕ) (h : ℕ) :
    greedy t u h ≤ stock u h := by
  cases h with
  | zero => exact Nat.zero_le _
  | succ h => rw [greedy]
              exact Nat.min_le_right _ _

theorem greedy_schedule (t u : ℕ → ℕ) : Schedule t u (greedy t u) := by
  refine ⟨rfl, ?_, stock_bound t u⟩
  intro h
  have hs : stock u h ≤ stock u (h+1) := total_mono u (by omega)
  have h₀ := stock_bound t u h
  rw [greedy]
  omega

theorem greedy_maximal {t u x : ℕ → ℕ} (hx : Schedule t u x) (h : ℕ) :
    x h ≤ greedy t u h := by
  induction h with
  | zero => rw [hx.1, greedy]
  | succ h ih =>
    have h₁ := (hx.2.1 h).2
    have h₂ := hx.2.2 (h+1)
    rw [greedy]
    omega

def unmatched (t u : ℕ → ℕ) (h : ℕ) := total t h - greedy t u h

theorem prefix_step (t u : ℕ → ℕ) (h : ℕ) :
    unmatched t u (h+1) =
    max (unmatched t u h) (total t (h+1) - stock u (h+1)) := by
  unfold unmatched
  rw [greedy, total]
  omega

theorem prefix_maximum (t u : ℕ → ℕ) (h b : ℕ) :
    unmatched t u h ≤ b ↔ ∀ j ≤ h, total t j ≤ b + total u (j-2) := by
  induction h with
  | zero =>
    constructor
    · intro _ j hj
      have : j = 0 := by omega
      rw [this, total]
      exact Nat.zero_le _
    · intro _
      exact Nat.zero_le _
  | succ h ih =>
    rw [prefix_step, Nat.max_le, ih, stock]
    constructor
    · rintro ⟨hs, ht⟩ j hj
      by_cases he : j = h+1
      · subst j; omega
      · exact hs j (by omega)
    · intro hs
      refine ⟨fun j hj => hs j (by omega), ?_⟩
      have := hs (h+1) (by omega)
      omega

theorem optimal_budget (t u : ℕ → ℕ) (h b : ℕ) :
    (∃ x, Schedule t u x ∧ total t h - x h ≤ b) ↔
      ∀ j ≤ h, total t j ≤ b + total u (j-2) := by
  rw [← prefix_maximum]
  constructor
  · rintro ⟨x,hx,loss⟩
    have := greedy_maximal hx h
    unfold unmatched
    omega
  · intro hx
    exact ⟨greedy t u, greedy_schedule t u, hx⟩

theorem first_order (t u : ℕ → ℕ) (h : ℕ) (hp : 1 ≤ h) :
    t 1 ≤ unmatched t u h := by
  have h₁ := (prefix_maximum t u h (unmatched t u h)).mp (Nat.le_refl _) 1 hp
  simpa [total] using h₁

theorem use_common_directions (t u : ℕ → ℕ) (h δ : ℕ) (hp : 1 ≤ h) :
    t 1 + ((unmatched t u h - t 1) - δ) = max (t 1) (unmatched t u h - δ) := by
  have := first_order t u h hp
  omega

theorem cost_at_most (t u : ℕ → ℕ) (h δ b : ℕ) :
    max (t 1) (unmatched t u h - δ) ≤ b ↔
    t 1 ≤ b ∧ ∀ j ≤ h, total t j ≤ (b+δ) + total u (j-2) := by
  rw [Nat.max_le, ← prefix_maximum]
  omega

/-- One order a and one supply of length b in the example B_a ⊕ F_b. -/
def oneAt (a : ℕ) (i : ℕ) : ℕ := if i = a then 1 else 0

theorem single_total (a h : ℕ) (ha : 0 < a) :
    total (oneAt a) h = if a ≤ h then 1 else 0 := by
  induction h with
  | zero => simp [total, Nat.ne_of_gt ha]
  | succ h ih =>
    rw [total, ih, oneAt]
    split_ifs <;> omega

theorem cancellation (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    unmatched (oneAt a) (oneAt b) a = 0 ↔ b + 2 ≤ a := by
  rw [← Nat.le_zero, prefix_maximum]
  constructor
  · intro h
    have at_a := h a le_rfl
    rw [single_total _ _ (by omega), single_total _ _ (by omega)] at at_a
    split_ifs at at_a <;> omega
  · intro h j hj
    rw [single_total _ _ (by omega), single_total _ _ (by omega)]
    split_ifs <;> omega

variable {k V : Type*} [Semiring k] [AddCommGroup V] [Module k V]

/-- The shorter top plus a shifted longer top lands on the longer
bottom after b iterates. Its projection modulo the image is unchanged. -/
theorem bridge (N : Module.End k V) (v w : V) (a b : ℕ)
    (gap : b+2 ≤ a) (short : (N^b) w = 0)
    (long : (N^a) v = 0) (last : (N^(a-1)) v ≠ 0) :
    let x := w + (N^(a-b-1)) v
    (∃ y, x = w + N y) ∧ (N^b) x = (N^(a-1)) v ∧
      (N^b) x ≠ 0 ∧ (N^(b+1)) x = 0 := by
  intro x
  have hx : (N^b) x = (N^(a-1)) v := by
    dsimp only [x]
    rw [map_add, short, zero_add, ← Module.End.mul_apply, ← pow_add,
        show b+(a-b-1) = a-1 by omega]
  refine ⟨⟨(N^(a-b-2)) v, ?_⟩, hx, hx.symm ▸ last, ?_⟩
  · dsimp only [x]
    rw [← Module.End.mul_apply, ← pow_succ', show a-b-2+1 = a-b-1 by omega]
  · rw [pow_succ', Module.End.mul_apply, hx, ← Module.End.mul_apply, ← pow_succ',
        show a-1+1 = a by omega, long]

end Cycle21
