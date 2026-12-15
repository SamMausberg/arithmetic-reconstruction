import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Finite descriptions of attained subadditive integer profiles
A single attaining size gives a finite system of tiles. Their costs,
with a linear penalty for getting the total size wrong, recover the
whole sequence, including its small exceptional values.
-/

namespace Profile
open Finset

def Subadd (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ x y, a (x + y) ≤ a x + a y

/-- Size k realizes the least ratio. Stated without division. -/
def Optimal (a : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ n, a k * n ≤ a n * k

variable {a : ℕ → ℕ} {k : ℕ}

theorem Subadd.multiple (h : Subadd a) (x m : ℕ) :
    a (x * m) ≤ a x * m := by
  induction m with
  | zero => simp [h.1]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (h.2 _ _).trans (Nat.add_le_add_right ih _)

theorem Subadd.linear (h : Subadd a) (n : ℕ) : a n ≤ a 1 * n := by
  simpa only [one_mul] using h.multiple 1 n

theorem Subadd.sum_bound (h : Subadd a) {ι : Type*} (s : Finset ι) (w x : ι → ℕ) :
    a (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, a (w i) * x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.1]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb]
    exact (h.2 _ _).trans (Nat.add_le_add (h.multiple _ _) ih)

/-- The excess above the rational supporting line, scaled to integers. -/
def excess (a : ℕ → ℕ) (k n : ℕ) : ℕ := a n * k - a k * n

theorem Optimal.excess_eq (h : Optimal a k) (n : ℕ) :
    excess a k n + a k * n = a n * k := Nat.sub_add_cancel (h.2 n)

theorem Optimal.excess_bound (h : Optimal a k) (ha : Subadd a) (n : ℕ) :
    a n * k ≤ a k * n + a 1 * k * k := by
  have he := Nat.mod_add_div n k
  have hr := (Nat.mod_lt n h.1).le
  have hb : a n ≤ a 1 * k + a k * (n / k) := by
    calc
      _ = a (n % k + k * (n / k)) := congrArg a he.symm
      _ ≤ a (n % k) + a (k * (n / k)) := ha.2 _ _
      _ ≤ a 1 * k + a k * (n / k) :=
        Nat.add_le_add ((ha.linear _).trans (Nat.mul_le_mul_left _ hr)) (ha.multiple _ _)
  have hy : k * (n / k) ≤ n := Nat.mul_div_le n k
  calc
    _ ≤ (a 1 * k + a k * (n / k)) * k := Nat.mul_le_mul_right k hb
    _ = a k * (k * (n / k)) + a 1 * k * k := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _

theorem Optimal.price (h : Optimal a k) (ha : Subadd a) (n t : ℕ) :
    a n ≤ a t + (a 1 * k) * ((n - t) + (t - n)) := by
  by_cases ht : t ≤ n
  · calc
      _ = a (t + (n - t)) := by rw [Nat.add_sub_of_le ht]
      _ ≤ a t + a (n - t) := ha.2 _ _
      _ ≤ a t + a 1 * (n - t) := Nat.add_le_add_left (ha.linear _) _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.le_mul_of_pos_right _ h.1) (Nat.le_add_right _ _)) _
  · have hnt : n < t := Nat.lt_of_not_ge ht
    have h₁ := (Nat.mul_le_mul_left (a k) hnt.le).trans (h.2 t)
    have hb : a n ≤ a t + a 1 * k := by
      apply Nat.le_of_mul_le_mul_right _ h.1
      rw [Nat.add_mul]
      exact (h.excess_bound ha n).trans (Nat.add_le_add_right h₁ _)
    exact hb.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)

theorem min_on_residue (a : ℕ → ℕ) (k : ℕ) (r : Fin k) :
    ∃ i, i % k = r.val ∧ ∀ n, n % k = r.val → excess a k i ≤ excess a k n := by
  classical
  have hex : ∃ v, ∃ i, i % k = r.val ∧ excess a k i = v :=
    ⟨excess a k r.val, r.val, Nat.mod_eq_of_lt r.isLt, rfl⟩
  obtain ⟨i, hi, hv⟩ := Nat.find_spec hex
  refine ⟨i, hi, fun n hn ↦ ?_⟩
  rw [hv]
  exact Nat.find_min' hex ⟨n, hn, rfl⟩

theorem Optimal.finite_residuals (h : Optimal a k) (ha : Subadd a) :
    ∃ L, k ≤ L ∧ ∀ n, ∃ i ≤ L, ∃ q, n = i + k * q ∧ a n = a i + a k * q := by
  classical
  choose b hb hmin using min_on_residue a k
  let L := max k (univ.sup b)
  refine ⟨L, le_max_left _ _, ?_⟩
  intro n
  by_cases hn : n ≤ L
  · exact ⟨n, hn, 0, by simp⟩
  let r : Fin k := ⟨n % k, Nat.mod_lt n h.1⟩
  let i := b r
  have hi : i ≤ L := le_trans (le_sup (f := b) (mem_univ r)) (le_max_right _ _)
  have he : i % k = n % k := hb r
  let q := n / k - i / k
  have hn' : n = i + k * q := by
    have hd : i / k ≤ n / k := Nat.div_le_div_right (show i ≤ n by omega)
    have hi' := Nat.mod_add_div i k
    have hn'' := Nat.mod_add_div n k
    dsimp [q]
    rw [Nat.mul_sub]
    omega
  refine ⟨i, hi, q, hn', le_antisymm ?_ ?_⟩
  · rw [hn']
    exact (ha.2 _ _).trans (Nat.add_le_add_left (ha.multiple _ _) _)
  · have he' : excess a k i ≤ excess a k n := hmin r n rfl
    apply Nat.le_of_mul_le_mul_right _ h.1
    calc
      _ = excess a k i + a k * n := by
        conv_rhs => rw [hn', Nat.mul_add, ← Nat.add_assoc, h.excess_eq]
        ring
      _ ≤ excess a k n + a k * n := Nat.add_le_add_right he' _
      _ = _ := h.excess_eq _


/-- A finite set of tile sizes and costs, and a cost per unit of size mismatch. -/
structure Menu (ι : Type*) where
  size : ι → ℕ
  cost : ι → ℕ
  penalty : ℕ

namespace Menu
variable {ι : Type*} [Fintype ι]

def value (M : Menu ι) (n : ℕ) (x : ι → ℕ) : ℕ :=
  let t := ∑ i, M.size i * x i
  ∑ i, M.cost i * x i + M.penalty * ((n-t) + (t-n))

def Describes (M : Menu ι) (a : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → IsLeast {v | ∃ x : ι → ℕ, (∀ i, x i ≤ n) ∧ v = M.value n x} (a n)

end Menu

/-- A uniform exact formula with one size variable per tile bounded by n.
The agent selecting tiles need not satisfy a hard equality. The same finite
penalty works for all sizes, including sizes smaller than the optimal tile. -/
theorem Optimal.finite_menu (h : Optimal a k) (ha : Subadd a) :
    ∃ L, ∃ M : Menu (Option (Fin (L+1))), M.Describes a := by
  classical
  obtain ⟨L, _, hL⟩ := h.finite_residuals ha
  let w : Option (Fin (L+1)) → ℕ := fun i ↦ i.elim k Fin.val
  let M : Menu (Option (Fin (L+1))) := ⟨w, a ∘ w, a 1 * k⟩
  refine ⟨L, M, ?_⟩
  intro n hn
  constructor
  · obtain ⟨i, hi, q, he, hv⟩ := hL n
    let t : Fin (L+1) := ⟨i, by omega⟩
    let x : Option (Fin (L+1)) → ℕ := fun j ↦ j.elim q (fun y ↦ if y = t then 1 else 0)
    have hq : q ≤ n := le_trans (Nat.le_mul_of_pos_left q h.1) (by omega)
    have sx : ∀ j, x j ≤ n := by
      intro j
      cases j with
      | none => exact hq
      | some y =>
        change (if y = t then 1 else 0) ≤ n
        split <;> omega
    have hw : ∑ j, w j * x j = n := by
      rw [Fintype.sum_option]
      simp [w, x, mul_ite, t]
      omega
    have hc : ∑ j, a (w j) * x j = a n := by
      rw [Fintype.sum_option]
      simp [w, x, mul_ite, t]
      omega
    refine ⟨x, sx, ?_⟩
    simp only [Menu.value, M, Function.comp_apply, hw, hc, Nat.sub_self,
      Nat.mul_zero, Nat.add_zero]
  · rintro _ ⟨x, _, rfl⟩
    exact (h.price ha n (∑ i, w i * x i)).trans
      (Nat.add_le_add_right (ha.sum_bound univ w x) _)

theorem Optimal.eventual (h : Optimal a k) (ha : Subadd a) :
    ∃ L, ∀ n ≥ L, a (n+k) = a n + a k := by
  choose b hb hmin using min_on_residue a k
  let L := univ.sup b
  refine ⟨L, ?_⟩
  intro n hn
  let r : Fin k := ⟨n % k, Nat.mod_lt n h.1⟩
  let i := b r
  have hi : i ≤ n := le_trans (le_sup (f := b) (mem_univ r)) hn
  let q := n / k - i / k
  have hq : n = i + k * q := by
    have hd : i / k ≤ n / k := Nat.div_le_div_right hi
    have hi' := Nat.mod_add_div i k
    have hn' := Nat.mod_add_div n k
    have he : i % k = n % k := hb r
    dsimp [q]
    rw [Nat.mul_sub]
    omega
  have hc : a n ≤ a i + a k * q := by
    rw [hq]
    exact (ha.2 _ _).trans (Nat.add_le_add_left (ha.multiple _ _) _)
  have he : excess a k i ≤ excess a k (n+k) := hmin r (n+k) (by simp [r])
  apply le_antisymm (ha.2 _ _)
  apply Nat.le_of_mul_le_mul_right _ h.1
  calc
    _ ≤ (a i + a k * q + a k) * k := Nat.mul_le_mul_right _ (Nat.add_le_add_right hc _)
    _ = excess a k i + a k * (n+k) := by
      conv_rhs => rw [hq, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc, h.excess_eq]
      ring
    _ ≤ excess a k (n+k) + a k * (n+k) := Nat.add_le_add_right he _
    _ = _ := h.excess_eq _

end Profile
