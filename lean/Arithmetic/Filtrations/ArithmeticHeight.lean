import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The determinant estimate in the uniform ramification theorem

The indices in this file start at zero. Input costs are natural numbers. Costs of
zero entries can be represented by a sufficiently large common cutoff. The
hypotheses of Reach are the entrywise consequences of a generating Smith basis.
The Peeling condition says that after the final isolated axes split, the last
remaining axis belongs to the lattice at its largest remaining exponent.

The main theorem is height_budget. The lower bound for uniform sharpness is
outside the present file.
-/

namespace IntegralKernel.Height
open Finset

/-- e n is (p−1) times the base-p weighted sum of the n thresholds. -/
def e (p : ℕ) (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => e p t i + (p-1) * (e p t i + t i)

/-- The maximal ordinary chain. -/
def endpoint (p : ℕ) (t : ℕ → ℕ) (i : ℕ) := e p t i + t i

def deficit (p : ℕ) (t d : ℕ → ℕ) (i : ℕ) := endpoint p t i - d i

variable {p n : ℕ} {t d b : ℕ → ℕ} {c : ℕ → ℕ → ℕ}

theorem e_zero (p : ℕ) (t : ℕ → ℕ) : e p t 0 = 0 := rfl

theorem e_step (p : ℕ) (t : ℕ → ℕ) (i : ℕ) :
    e p t (i+1) = e p t i + (p-1) * endpoint p t i := rfl

theorem e_mono (p : ℕ) (t : ℕ → ℕ) : Monotone (e p t) :=
  monotone_nat_of_le_succ fun i => by rw [e_step]; exact Nat.le_add_right _ _

theorem e_mul (hp : 2 ≤ p) (t : ℕ → ℕ) (i : ℕ) :
    e p t (i+1) + t i = p * endpoint p t i := by
  rw [e_step, endpoint]
  have h : (p-1+1)*(e p t i + t i) = p * (e p t i + t i) := by
    rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [← h]
  ring

theorem e_growth (hp : 2 ≤ p) (t : ℕ → ℕ) (i : ℕ) :
    e p t i + endpoint p t i ≤ e p t (i+1) := by
  rw [e_step]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

theorem e_double (hp : 2 ≤ p) (t : ℕ → ℕ) (i : ℕ) :
    2 * e p t i + t i ≤ e p t (i+1) := by
  have h := e_growth hp t i
  unfold endpoint at h
  omega

/-- One can satisfy the entry bound by an input, an earlier row, or an
earlier Frobenius image. For the last source the stability cost of the
entry from l to j is at least d j − p*d l. -/
structure Reach (p n : ℕ) (t d : ℕ → ℕ) (c : ℕ → ℕ → ℕ) : Prop where
  hp : 2 ≤ p
  ordered_t : ∀ {i j : ℕ}, i ≤ j → j < n → t i ≤ t j
  ordered_d : ∀ {i j : ℕ}, i ≤ j → j < n → d i ≤ d j
  lower : ∀ i, i < n → t i ≤ d i
  origin : ∀ i, i < n → ∀ j, j < n →
      d j ≤ t i + c i j ∨
      ∃ k < i, t k + c k j ≤ t i + c i j ∨
        ∃ l < n, t k + p * c k l + (d j - p * d l) ≤ t i + c i j
  pivot : ∀ i, i < n → ∃ k ≤ i, ∃ j < n, i ≤ j ∧ c k j = 0

/-- The coordinate projection on axis j starts no earlier than its
corresponding Smith exponent. -/
def Isolated (n : ℕ) (t : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∀ i, i < n → t j ≤ t i + c i j

/-- b j is an exponent giving a pure multiple of axis j in T. -/
structure Peeling (n : ℕ) (t d b : ℕ → ℕ) (c : ℕ → ℕ → ℕ) : Prop where
  input : ∀ i, i < n → b i ≤ d i
  tail : ∀ j, j < n → (∀ k, j < k → k < n → Isolated n t c k) → b j ≤ t j

namespace Reach

theorem entry (H : Reach p n t d c) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
    d j ≤ endpoint p t i + c i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    rcases H.origin i hi j hj with hz | ⟨k,hki,hk | ⟨l,hl,hkl⟩⟩
    · unfold endpoint
      omega
    · have hb := ih k hki (by omega) j hj
      have he := e_mono p t hki.le
      unfold endpoint at *
      omega
    · have hb := Nat.mul_le_mul_left p (ih k hki (by omega) l hl)
      rw [Nat.mul_add, ← e_mul H.hp] at hb
      have he := e_mono p t (show k+1 ≤ i by omega)
      unfold endpoint
      omega

theorem weight_le (H : Reach p n t d c) (i : ℕ) (hi : i < n) :
    d i ≤ endpoint p t i := by
  obtain ⟨k,hk,j,hj,hij,hc⟩ := H.pivot i hi
  have hb := H.entry k (by omega) j hj
  have hd := H.ordered_d hij hj
  have ht := H.ordered_t hk hi
  have he := e_mono p t hk
  unfold endpoint at *
  omega

theorem next_cut (H : Reach p n t d c) (i : ℕ) (hi : i+1 < n) :
    d (i+1) ≤ t (i+1) + e p t i ∨
    d (i+1) + t i ≤ t (i+1) + p * d i := by
  by_cases h : d (i+1) ≤ t (i+1) + e p t i
  · exact Or.inl h
  right
  obtain ⟨k,hk,j,hj,hij,hc⟩ := H.pivot (i+1) hi
  have hd := H.ordered_d hij hj
  have keq : k = i+1 := by
    by_contra hki
    have hb := H.entry k (by omega) j hj
    have ht := H.ordered_t hk hi
    have he := e_mono p t (show k ≤ i by omega)
    unfold endpoint at hb
    omega
  subst k
  rcases H.origin (i+1) hi j hj with hz | ⟨k,hki,hk | ⟨l,hl,hkl⟩⟩
  · omega
  · have hb := H.entry k (by omega) j hj
    have he := e_mono p t (show k ≤ i by omega)
    unfold endpoint at hb
    omega
  · by_cases hlt : k < i
    · have hb := Nat.mul_le_mul_left p (H.entry k (by omega) l hl)
      rw [Nat.mul_add, ← e_mul H.hp] at hb
      have he := e_mono p t (show k+1 ≤ i by omega)
      omega
    have keq : k = i := by omega
    subst k
    by_cases hli : l ≤ i
    · have hb := Nat.mul_le_mul_left p (H.ordered_d hli (by omega))
      omega
    have hb := H.entry i (by omega) l hl
    have hdl := H.ordered_d (show i+1 ≤ l by omega) hl
    have hc' := Nat.le_mul_of_pos_left (c i l) (show 0 < p from lt_of_lt_of_le (by decide) H.hp)
    unfold endpoint at hb
    omega

theorem deficit_step (H : Reach p n t d c) (i : ℕ) (hi : i+1 < n) :
    deficit p t d i ≤ deficit p t d (i+1) := by
  unfold deficit
  rcases H.next_cut i hi with h | h
  · have he := e_growth H.hp t i
    unfold endpoint at *
    omega
  · have hd := H.weight_le i (by omega)
    have hb := Nat.le_mul_of_pos_left (endpoint p t i - d i)
      (show 0 < p from lt_of_lt_of_le (by decide) H.hp)
    rw [Nat.mul_sub, ← e_mul H.hp] at hb
    unfold endpoint at *
    omega

theorem deficit_mono (H : Reach p n t d c) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    deficit p t d i ≤ deficit p t d j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (H.deficit_step j hj)

end Reach

/-- The least exponent of a diagonal perturbation in column j. -/
def allowance (p n : ℕ) (t b : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :=
  (range n).sup fun i => b j - (t i + p * c i j)

def budget (p n : ℕ) (t b : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (r : ℕ) :=
  ∑ j ∈ range r, allowance p n t b c j

theorem allowance_spec {i : ℕ} (hi : i < n) (j : ℕ) :
    b j ≤ allowance p n t b c j + t i + p * c i j := by
  have h : b j - (t i + p * c i j) ≤ allowance p n t b c j :=
    Finset.le_sup (f := fun k => b j - (t k + p * c k j)) (mem_range.mpr hi)
  omega

theorem allowance_le (H : Reach p n t d c) (B : Peeling n t d b c)
    (j : ℕ) (hj : j < n) : allowance p n t b c j ≤ e p t j := by
  apply Finset.sup_le
  intro i hi
  have hi' := mem_range.mp hi
  have hb := B.input j hj
  by_cases hij : i ≤ j
  · have hw := H.entry i hi' j hj
    have he := e_mono p t hij
    have hp := Nat.le_mul_of_pos_left (c i j) (show 0 < p from lt_of_lt_of_le (by decide) H.hp)
    unfold endpoint at hw
    omega
  · have hw := H.weight_le j hj
    have ht := H.ordered_t (show j ≤ i by omega) hi'
    unfold endpoint at hw
    omega

theorem budget_le (H : Reach p n t d c) (B : Peeling n t d b c)
    (r : ℕ) (hr : r ≤ n) : budget p n t b c r ≤ e p t r := by
  induction r with
  | zero => simp [budget]
  | succ r ih =>
      unfold budget at *
      rw [sum_range_succ]
      have h := ih (by omega)
      have ha := allowance_le H B r (by omega)
      have he := e_double H.hp t r
      omega

theorem budget_endpoint (H : Reach p n t d c) (B : Peeling n t d b c)
    (r : ℕ) (hr : n = r+1) : budget p n t b c n ≤ endpoint p t r := by
  subst n
  have hb := budget_le H B r (by omega)
  have ha : allowance p (r+1) t b c r ≤ t r := by
    apply Finset.sup_le
    intro i _
    have h := B.tail r (by omega) (by intro k hk hk'; omega)
    omega
  unfold budget at *
  rw [sum_range_succ]
  exact Nat.add_le_add hb ha

theorem isolated_zero (H : Reach p n t d c) (B : Peeling n t d b c)
    {j : ℕ} (hj : j < n) (hc : Isolated n t c j)
    (tail : ∀ k, j < k → k < n → Isolated n t c k) :
    allowance p n t b c j = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  have h := hc i (mem_range.mp hi)
  have hb := B.tail j hj tail
  have hp := Nat.le_mul_of_pos_left (c i j) (show 0 < p from lt_of_lt_of_le (by decide) H.hp)
  omega

theorem budget_deficit (H : Reach p n t d c) (B : Peeling n t d b c)
    (r : ℕ) (hr : r < n) (tail : ∀ k, r < k → k < n → Isolated n t c k) :
    budget p n t b c (r+1) ≤ p * deficit p t d r := by
  induction r with
  | zero =>
      have h := allowance_le H B 0 hr
      rw [e_zero] at h
      simp [budget,Nat.eq_zero_of_le_zero h]
  | succ r ih =>
      by_cases hx : Isolated n t c (r+1)
      · have ht : ∀ k, r < k → k < n → Isolated n t c k := by
          intro k hk hkn
          rcases (show k = r+1 ∨ r+1 < k by omega) with rfl | h
          · exact hx
          · exact tail k h hkn
        have he := Nat.mul_le_mul_left p (H.deficit_step r hr)
        have h := isolated_zero H B hr hx tail
        unfold budget at *
        rw [sum_range_succ,h,add_zero]
        exact (ih (by omega) ht).trans he
      · have bad : d (r+1) < t (r+1) + e p t r := by
          by_contra h
          apply hx
          intro i hi
          by_cases hir : i ≤ r
          · have hw := H.entry i hi (r+1) hr
            have he := e_mono p t hir
            unfold endpoint at hw
            omega
          · have ht := H.ordered_t (show r+1 ≤ i by omega) hi
            omega
        have ha : allowance p n t b c (r+1) ≤ t (r+1) + e p t r - d (r+1) := by
          apply Finset.sup_le
          intro i hi
          have hi' := mem_range.mp hi
          have hb := B.tail (r+1) hr tail
          by_cases hir : i ≤ r
          · have hw := H.entry i hi' (r+1) hr
            have he := e_mono p t hir
            have hp := Nat.le_mul_of_pos_left (c i (r+1))
              (show 0 < p from lt_of_lt_of_le (by decide) H.hp)
            unfold endpoint at hw
            omega
          · have ht := H.ordered_t (show r+1 ≤ i by omega) hi'
            omega
        have hs := budget_le H B r (by omega)
        have hm := allowance_le H B r (by omega)
        have hg := e_double H.hp t r
        have hp := Nat.mul_le_mul_right (deficit p t d (r+1)) H.hp
        unfold budget at *
        rw [sum_range_succ,sum_range_succ]
        unfold deficit endpoint at *
        omega

/-- The two height inequalities for every inverse entry once its determinant
and the weighted row valuations satisfy the indicated bounds. -/
theorem height_budget (H : Reach p n t d c) (B : Peeling n t d b c) :
    budget p n t b c n ≤ e p t n ∧
    ∀ i < n, ∀ j < n,
      budget p n t b c n + p * d j ≤ e p t n + t i + p * c i j := by
  refine ⟨budget_le H B n le_rfl, ?_⟩
  intro i hi j hj
  cases n with
  | zero => omega
  | succ r =>
      by_cases hir : i < r
      · have hw := Nat.mul_le_mul_left p (H.entry i hi j hj)
        rw [Nat.mul_add,← e_mul H.hp] at hw
        have he := e_mono p t (show i+1 ≤ r by omega)
        have hs := budget_endpoint H B r rfl
        have hg := e_growth H.hp t r
        omega
      · have eq : i = r := by omega
        subst i
        have hd := Nat.mul_le_mul_left p (H.ordered_d (show j ≤ r by omega) hi)
        have hw := H.weight_le r hi
        have hs := budget_deficit H B r hi (by intro k hk hkn; omega)
        have he := Nat.mul_le_mul_left p hw
        rw [← e_mul H.hp] at he
        unfold deficit at hs
        rw [Nat.mul_sub,← e_mul H.hp] at hs
        omega

end IntegralKernel.Height
