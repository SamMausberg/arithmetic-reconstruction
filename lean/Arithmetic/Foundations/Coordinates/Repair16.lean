import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two parts of the repair argument.
(1) Order of largest minimizers and the directed transport inequality.
(2) The numerical step in the extension bound and the logic of the
    verifier with a single omitted right member.
-/

namespace Repair16
open Finset

section Lattice
variable {L : Type*} [Lattice L]

def LargestMin (f : L → ℚ) (X : L) : Prop :=
  (∀ U, f X ≤ f U) ∧ ∀ U, f X = f U → U ≤ X

theorem compare {f g : L → ℚ} {X Y : L}
    (sub : ∀ U V, g (U ⊓ V) + g (U ⊔ V) ≤ g U + g V)
    (inc : Monotone (fun U => f U - g U))
    (hx : LargestMin f X) (hy : LargestMin g Y) : X ≤ Y := by
  have h : f (X ⊓ Y) - g (X ⊓ Y) ≤ f X - g X := inc inf_le_left
  have eq : g Y = g (X ⊔ Y) := by
    linarith [sub X Y, hx.1 (X ⊓ Y), hy.1 (X ⊔ Y)]
  exact le_trans le_sup_left (hy.2 _ eq)

end Lattice

/-- A list and a repair both contain the componentwise intersection.
Its slopes z dominate both ordered lists x,y. -/
theorem directed {ι : Type*} (s : Finset ι) (x y z : ι → ℚ)
    (hx : ∀ i ∈ s, x i ≤ z i) (hy : ∀ i ∈ s, y i ≤ z i) :
    ∑ i ∈ s, max (y i - x i) 0 ≤ (∑ i ∈ s, z i) - ∑ i ∈ s, x i := by
  rw [← sum_sub_distrib]
  refine sum_le_sum (fun i hi => ?_)
  exact max_le (by linarith [hy i hi]) (sub_nonneg.mpr (hx i hi))

/-- A nonintegral entry can only be moved to one side or the other. -/
theorem rounding (a b x : ℚ) (u j : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a * (1 - x)) (b * x) ≤
    a * max ((j : ℚ) - (u+x)) 0 + b * max ((u+x) - (j : ℚ)) 0 := by
  rcases le_or_gt j u with h | h
  · refine le_trans (min_le_right _ _) ?_
    have jle : (j : ℚ) ≤ (u : ℚ) := by exact_mod_cast h
    have t : x ≤ max ((u : ℚ) + x - j) 0 := le_max_of_le_left (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg ha (le_max_right _ _))
      (mul_le_mul_of_nonneg_left t hb)
  · refine le_trans (min_le_left _ _) ?_
    have ult : (u : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast h
    have t : 1 - x ≤ max ((j : ℚ) - (u+x)) 0 := le_max_of_le_left (by linarith)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left t ha)
      (mul_nonneg hb (le_max_right _ _))

theorem extension_budget (m d a b : ℕ) (hd : 0 < d) (h : a + b < m + d) :
    max m a + max m b < 2*m + d := by omega

theorem six_prices (n d t u v w x y z : ℕ)
    (account : n = t + (u+v+w+x+y+z) + 2*d) :
    u ≤ (n-2*d)/6 ∨ v ≤ (n-2*d)/6 ∨ w ≤ (n-2*d)/6 ∨
    x ≤ (n-2*d)/6 ∨ y ≤ (n-2*d)/6 ∨ z ≤ (n-2*d)/6 := by omega

def nae (x y z : Bool) : Bool := (!(x == y) || !(y == z))

theorem and_test (x y z : Bool) :
    (nae (!x) (!y) z && nae (!z) x false && nae (!z) y false) = true ↔
      z = (x && y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem triangle (x y z : Bool) :
    (x == y).toNat + (y == z).toNat + (z == x).toNat =
      if nae x y z then 1 else 3 := by
  cases x <;> cases y <;> cases z <;> decide

/-- The terminal equation and every link force every preceding mask to vanish. -/
theorem linked {U : Type*} [Zero U] (y : ℕ → U) (R : ℕ)
    (links : ∀ r, r < R → y r = y (r+1)) (last : y R = 0) :
    ∀ j, j ≤ R → y j = 0 := by
  have same : ∀ i, i ≤ R → y 0 = y i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (links i (by omega))
  exact fun j hj => (same j hj).symm.trans ((same R le_rfl).trans last)

/-- A missing label gives the shear that changes the initial bit. -/
theorem one_omission {U : Type*} [Zero U] (u : U) (R r : ℕ) (hr : r < R) :
    ∃ s : ℕ → U, s 0 = u ∧ s R = 0 ∧ ∀ j, j ≠ r → s j = s (j+1) := by
  refine ⟨fun j => if j ≤ r then u else 0, if_pos (by omega), if_neg (by omega), ?_⟩
  intro j hj
  dsimp only
  split <;> split <;> first | rfl | omega

end Repair16
