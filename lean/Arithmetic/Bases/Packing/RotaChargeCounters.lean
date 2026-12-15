import Arithmetic.Bases.Packing.RotaChargeChoice
import Arithmetic.Bases.Arrays.RotaRegularMatch

/-!
# Accounting for the load on one destination

The local potential compares a column with each other column separately.
If the cheaper destination was unlocked, a new linear dependence pays for
the increase in the difference between the counters.
-/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


def counter (n : ι → ℕ) (j k : ι) := n k + if k = j then 1 else 0

omit [Fintype ι] in
@[simp] lemma counter_self (n : ι → ℕ) (j : ι) : counter n j j = n j + 1 := by simp [counter]
omit [Fintype ι] in
lemma counter_other (n : ι → ℕ) {j k : ι} (h : k ≠ j) : counter n j k = n k := by
  simp [counter,h]
omit [Fintype ι] in
lemma counter_le (n : ι → ℕ) (j k : ι) : n k ≤ counter n j k := Nat.le_add_right _ _

lemma counter_total (n : ι → ℕ) (j : ι) : ∑ k, counter n j k = ∑ k, n k + 1 := by
  simp [counter,sum_add_distrib]

def localCost (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (R : Finset α)
    (n : ι → ℕ) (j k : ι) := n j - (n k + 1) + due M (base b f R j) (cells T b k)

structure Control (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (R : Finset α)
    (U : ι ⊕ α → Finset (ι ⊕ α)) (t : ℕ) (n : ι → ℕ) : Prop where
  charges : ∀ j, (paid (U (.inl j))).card ≤ n j
  total : (∑ j, n j) + due M (free R T) T ≤ (used R T).ncard + rk M T
  compare : ∀ j, ∑ k, localCost M T b f R n j k ≤ T.ncard + ((t-1)+t) * n j

omit [DecidableEq α] [DecidableEq ι] in
lemma count_cells (T : Set α) (b : α → ι) :
    ∑ j, (cells T b j).ncard = T.ncard :=
  (Regular.count_all T b).symm

lemma init (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (t : ℕ) :
    Control M T b f {f} (fun _ => ∅) t (fun _ => 0) := by
  constructor
  · simp [paid]
  · rw [sum_const_zero,zero_add]
    have ht := due_mono M T (Set.empty_subset (free {f} T))
    have he : due M ∅ T ≤ rk M T := by
      rw [due,Set.empty_union]
      exact Nat.sub_le _ _
    exact (ht.trans he).trans (Nat.le_add_left _ _)
  intro j
  simp only [mul_zero, add_zero]
  rw [← count_cells T b]
  refine sum_le_sum fun k _ => ?_
  simpa only [localCost,Nat.zero_sub,zero_add] using due_size M (base b f {f} j) (cells T b k)

omit [Fintype ι] in
lemma local_decreasing {n' : ι → ℕ} (hr : R ⊆ R') (hjk : n' j = n j)
    (hg : n k ≤ n' k) :
    localCost M T b f R' n' j k ≤ localCost M T b f R n j k := by
  unfold localCost
  have h := due_mono M (cells T b k) (base_mono b f j hr)
  omega

lemma Chosen.local_step (h : Chosen M T c b f R P n x j) (hr : R ⊆ R')
    (hb : ∀ i, M.IsBase (fiber b i)) (ht : x ∈ T)
    (hnew : x ∈ M.closure (base b f R' j)) (k : ι) :
    localCost M T b f R' (counter n j) j k ≤ localCost M T b f R n j k +
      if k ∈ locks T c b P (c x) then 1 else 0 := by
  unfold localCost
  rw [counter_self]
  have hc := counter_le n j k
  have hq := due_mono M (cells T b k) (base_mono b f j hr)
  by_cases hh : k ∈ locks T c b P (c x)
  · rw [if_pos hh]
    omega
  rw [if_neg hh]
  by_cases hlt : n k < n j
  · have hin := (h.quiet ht).transfer j k (h.cheaper ht hlt hh)
    have hd := due_drop (base_mono b f j hr) (all_ground hb x) h.legal.1 hin hnew
    omega
  omega

lemma Chosen.column_step (h : Chosen M T c b f R P n x j) (hr : R ⊆ R')
    (hb : ∀ i, M.IsBase (fiber b i)) (ht : x ∈ T)
    (hnew : x ∈ M.closure (base b f R' j)) (L : Ledger (tag T c) (name b) f R P U)
    (hrow : ∀ i, (cells T c i).ncard ≤ t)
    (C : Control M T b f R U t n) :
    ∀ l, ∑ k, localCost M T b f R' (counter n j) l k ≤ T.ncard + ((t-1)+t) * counter n j l := by
  intro l
  by_cases hl : l = j
  · subst l
    have he := sum_le_sum (s := univ) (fun k _ => h.local_step hr hb ht hnew k)
    rw [sum_add_distrib, ← card_filter] at he
    have hlocks : (univ.filter fun k => k ∈ locks T c b P (c x)) = locks T c b P (c x) := by
      ext
      simp
    rw [hlocks] at he
    rw [counter_self,Nat.mul_succ,← add_assoc]
    exact he.trans (Nat.add_le_add (C.compare _) (locks_bound L hrow _))
  rw [counter_other n hl]
  exact le_trans (sum_le_sum (fun k _ =>
    local_decreasing hr (counter_other n hl) (counter_le n j k))) (C.compare l)

end Rota.Charge
