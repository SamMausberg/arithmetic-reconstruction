import Arithmetic.Foundations.Coordinates.Passes16
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
Tracking rational targets on a stream of finite ground sets, identified
with the same finite type. The only greedy hypothesis is saturation on
strict prefixes. No restriction is made on how consecutive ranks relate.
All sums through time t use indices 0,...,t-1.
-/
namespace Streams17

open Finset Passes16

variable {α : Type*} [Fintype α]

def deficit (x y : ℕ → α → ℚ) (t : ℕ) (i : α) : ℚ :=
  ∑ s ∈ range t, (x s i - y s i)

def excess (r : ℕ → Finset α → ℚ) (x : ℕ → α → ℚ)
    (t : ℕ) (S : Finset α) : ℚ :=
  ∑ s ∈ range t, (r s S - ∑ i ∈ S, x s i)

def allowance (r : ℕ → Finset α → ℚ) (x : ℕ → α → ℚ) (D : ℚ) : Prop :=
  0 ≤ D ∧ (∀ a t : ℕ, a ≤ t → ∀ S, -D ≤ excess r x t S - excess r x a S) ∧
    ∀ t, excess r x t univ ≤ D

def feasible (r : ℕ → Finset α → ℚ) (y : ℕ → α → ℚ) : Prop :=
  (∀ t S, (∑ i ∈ S, y t i) ≤ r t S) ∧ ∀ t, (∑ i, y t i) = r t univ

def tracks (x y : ℕ → α → ℚ) : Prop :=
  ∃ R : ℚ, 0 ≤ R ∧ ∀ t i, |deficit x y t i| ≤ R

variable (r : ℕ → Finset α → ℚ) (x y : ℕ → α → ℚ)

omit [Fintype α] in
lemma step_sum (t : ℕ) (S : Finset α) :
    (∑ i ∈ S, deficit x y (t+1) i) =
    (∑ i ∈ S, deficit x y t i) + (∑ i ∈ S, x t i) - ∑ i ∈ S, y t i := by
  simp only [deficit, sum_range_succ, sum_add_distrib, sum_sub_distrib]
  ring

omit [Fintype α] in
lemma step_excess (t : ℕ) (S : Finset α) :
    excess r x (t+1) S = excess r x t S + (r t S - ∑ i ∈ S, x t i) :=
  sum_range_succ _ t

lemma total (ok : feasible r y) (t : ℕ) :
    (∑ i, deficit x y t i) + excess r x t univ = 0 := by
  induction t with
  | zero => simp [deficit, excess]
  | succ t ih =>
    rw [step_sum, step_excess, ok.2]
    linarith

/-- Necessity does not depend on how the choices were found. -/
theorem necessary (ok : feasible r y) (h : tracks x y) : ∃ D, allowance r x D := by
  obtain ⟨R, hR, bound⟩ := h
  let W : ℚ := Fintype.card α * R
  have w : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) hR
  have small (t : ℕ) (S : Finset α) :
      -W ≤ (∑ i ∈ S, deficit x y t i) ∧ (∑ i ∈ S, deficit x y t i) ≤ W := by
    have hi := sum_le_sum (s := S) (fun i _ => (abs_le.mp (bound t i)).2)
    have lo := sum_le_sum (s := S) (fun i _ => (abs_le.mp (bound t i)).1)
    rw [sum_const, nsmul_eq_mul] at hi lo
    have hcard : (S.card : ℚ) ≤ Fintype.card α := by exact_mod_cast card_le_univ S
    have hh := mul_le_mul_of_nonneg_right hcard hR
    dsimp [W]
    constructor <;> linarith
  refine ⟨2*W, by linarith, ?_, ?_⟩
  · intro a t at' S
    have grow : Monotone (fun s => (∑ i ∈ S, deficit x y s i) + excess r x s S) := by
      apply monotone_nat_of_le_succ
      intro s
      dsimp
      rw [step_sum, step_excess]
      linarith [ok.1 s S]
    have inc := grow at'
    dsimp at inc
    linarith [(small a S).1, (small t S).2]
  · intro t
    linarith [total r x y ok t, (small t univ).1]

/-- The correction is the current excess less its greatest value to date. -/
def correction (t : ℕ) (S : Finset α) : ℚ :=
  excess r x t S - (range (t+1)).sup' (nonempty_range_iff.mpr (by omega))
    (fun s => excess r x s S)

omit [Fintype α] in
lemma corrected_step (t : ℕ) (S : Finset α) :
    correction r x (t+1) S ≤ correction r x t S + r t S - ∑ i ∈ S, x t i := by
  have peak :
      (range (t+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun s => excess r x s S)
       ≤ (range (t+1+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun s => excess r x s S) := by
    apply sup'_le
    intro s hs
    exact le_sup' (f := fun b => excess r x b S)
      (show s ∈ range (t+1+1) by simp only [mem_range] at hs ⊢; omega)
  unfold correction
  rw [step_excess]
  linarith

lemma correction_bounds {D : ℚ} (h : allowance r x D) (t : ℕ) (S : Finset α) :
    -D ≤ correction r x t S ∧ correction r x t S ≤ 0 := by
  unfold correction
  constructor
  · rw [le_sub_comm]
    apply sup'_le
    intro a ha
    have ha' : a ≤ t := by simp only [mem_range] at ha; omega
    linarith [h.2.1 a t ha' S]
  · exact sub_nonpos.mpr (le_sup' (f := fun b => excess r x b S)
      (show t ∈ range (t+1) by simp))

omit [Fintype α] in
lemma correction_le_excess (t : ℕ) (S : Finset α) :
    correction r x t S ≤ excess r x t S := by
  apply sub_le_self
  have hz : excess r x 0 S = 0 := by simp [excess]
  rw [← hz]
  exact le_sup' (f := fun b => excess r x b S) (show 0 ∈ range (t+1) by simp)

variable [DecidableEq α]

/-- The comparison on the Boolean lattice. A positive maximum descends
through smaller maximizing sets until it hits a nonpositive boundary. -/
lemma setMaximum (f : Finset α → ℚ) (zero : f ∅ ≤ 0)
    (bend : ∀ S, 0 < f S → ∃ i ∈ S, ∃ j ∉ S,
      2 * f S ≤ f (S.erase i) + f (insert j S)) :
    ∀ S, f S ≤ 0 := by
  obtain ⟨A, _, maxA⟩ := exists_max_image (univ : Finset α).powerset f
    ⟨∅, by simp⟩
  have high (S : Finset α) := maxA S (by simp)
  have a : f A ≤ 0 := by
    by_contra! pos
    have down (k : ℕ) : ∀ S : Finset α, S.card = k → f S = f A → False := by
      induction k with
      | zero =>
        intro S hs h
        rw [card_eq_zero.mp hs] at h
        linarith
      | succ k ih =>
        intro S hs h
        obtain ⟨i, hi, j, _, step⟩ := bend S (by linarith)
        exact ih (S.erase i) (by rw [card_erase_of_mem hi, hs]; omega)
          (by linarith [high (S.erase i), high (insert j S)])
    exact down A.card A rfl rfl
  exact fun S => (high S).trans a


/-- A maximizing basis for the accumulated deficit including today's
demand saturates every strict initial weight segment. -/
def strictPrefixes (r : ℕ → Finset α → ℚ) (x y : ℕ → α → ℚ) : Prop :=
  (∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) ∧
  ∀ t S, (∀ i ∈ S, ∀ j ∉ S, deficit x y t j + x t j < deficit x y t i + x t i) →
    (∑ i ∈ S, y t i) = r t S

omit [Fintype α] [DecidableEq α] in
lemma strict_step (rule : strictPrefixes r x y) (t : ℕ) (S : Finset α)
    (gap : ∀ i ∈ S, ∀ j ∉ S, deficit x y (t+1) j + 1 < deficit x y (t+1) i) :
    (∑ i ∈ S, deficit x y (t+1) i) + correction r x (t+1) S ≤
      (∑ i ∈ S, deficit x y t i) + correction r x t S := by
  have hits : (∑ i ∈ S, y t i) = r t S := by
    apply rule.2
    intro i hi j hj
    have ij := gap i hi j hj
    simp only [deficit, sum_range_succ] at ij ⊢
    linarith [(rule.1 t i).1, (rule.1 t j).2]
  rw [step_sum, hits]
  linarith [corrected_step r x t S]

/-- All subset bounds at once. The staircase term is sharp already for
the class of rank-one problems; see the written carpool comparison. -/
theorem corrected_bound {D : ℚ} (h : allowance r x D) (rule : strictPrefixes r x y)
    (t : ℕ) (S : Finset α) :
    (∑ i ∈ S, deficit x y t i) + correction r x t S ≤
      cap (1+2*D) (Fintype.card α) S.card := by
  induction t generalizing S with
  | zero =>
    have card : (S.card : ℚ) ≤ Fintype.card α := by exact_mod_cast card_le_univ S
    have p : 0 ≤ cap (1+2*D) (Fintype.card α) S.card :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith [h.1]) (Nat.cast_nonneg _))
        (sub_nonneg.mpr card)) (by norm_num)
    have b := (correction_bounds r x h 0 S).2
    simp only [deficit, range_zero, sum_empty, sum_const_zero, zero_add]
    exact b.trans p
  | succ t ih =>
    let f (A : Finset α) :=
      (∑ i ∈ A, deficit x y (t+1) i) + correction r x (t+1) A -
        cap (1+2*D) (Fintype.card α) A.card
    have zero : f ∅ ≤ 0 := by
      simpa [f, cap] using (correction_bounds r x h (t+1) ∅).2
    apply sub_nonpos.mp
    apply setMaximum f zero
    intro A pos
    by_cases cut : ∀ i ∈ A, ∀ j ∉ A, deficit x y (t+1) j + 1 < deficit x y (t+1) i
    · have b := (strict_step r x y rule t A cut).trans (ih A)
      exact False.elim ((not_lt.mpr (sub_nonpos.mpr b)) pos)
    push_neg at cut
    obtain ⟨i, hi, j, hj, ij⟩ := cut
    refine ⟨i, hi, j, hj, ?_⟩
    have p := cap_curvature (1+2*D) (Fintype.card α) A.card (card_pos.mpr ⟨i, hi⟩)
    have del := sum_erase_add A (deficit x y (t+1)) hi
    dsimp [f]
    rw [card_erase_of_mem hi, card_insert_of_notMem hj, sum_insert hj]
    linarith [(correction_bounds r x h (t+1) A).2,
      (correction_bounds r x h (t+1) (A.erase i)).1,
      (correction_bounds r x h (t+1) (insert j A)).1]

theorem tracking_bound {D : ℚ} (h : allowance r x D) (ok : feasible r y)
    (rule : strictPrefixes r x y) (t : ℕ) (i : α) :
    |deficit x y t i| ≤ ((Fintype.card α : ℚ) + 1)*D + (Fintype.card α - (1 : ℚ))/2 := by
  have s := corrected_bound r x y h rule t {i}
  have c := corrected_bound r x y h rule t (univ.erase i)
  have hi := mem_univ i
  have n : 1 ≤ Fintype.card α := card_pos.mpr ⟨i, hi⟩
  obtain ⟨first, last⟩ := endpoints (Fintype.card α) (1+2*D) n
  rw [sum_singleton, card_singleton, first] at s
  rw [card_erase_of_mem hi, card_univ, last] at c
  have erase := sum_erase_add univ (deficit x y t) hi
  have m : excess r x t univ ≤ D := h.2.2 t
  apply abs_le.mpr
  constructor
  · linarith [(correction_bounds r x h t (univ.erase i)).1, total r x y ok t]
  · linarith [(correction_bounds r x h t {i}).1, h.1]

/-- For each feasible rule saturating strict prefixes, bounded discrepancy
is equivalent both to the interval test and to the existence of any
feasible trajectory with bounded discrepancy. -/
theorem same_obstruction (ok : feasible r y) (rule : strictPrefixes r x y) :
    (tracks x y ↔ ∃ D, allowance r x D) ∧
    (tracks x y ↔ ∃ u, feasible r u ∧ tracks x u) := by
  have suffices' : (∃ D, allowance r x D) → tracks x y := by
    rintro ⟨D,h⟩
    let C := ((Fintype.card α : ℚ) + 1)*D + (Fintype.card α - (1 : ℚ))/2
    exact ⟨max C 0, le_max_right _ _, fun t i =>
      (tracking_bound r x y h ok rule t i).trans (le_max_left _ _)⟩
  exact ⟨⟨necessary r x y ok, suffices'⟩, fun h => ⟨y,ok,h⟩,
    fun ⟨u,hu,hb⟩ => suffices' (necessary r x u hu hb)⟩


/-- Matroid rank in the unit-increment, diminishing-returns presentation. -/
def rankLaws (p : Finset α → ℚ) : Prop :=
  p ∅ = 0 ∧
  (∀ S : Finset α, ∀ i ∈ S, p S - p (S.erase i) = 0 ∨ p S - p (S.erase i) = 1) ∧
  ∀ S T : Finset α, S ⊆ T → ∀ i ∈ S, p T - p (T.erase i) ≤ p S - p (S.erase i)

def fills (p : Finset α → ℚ) (w : α → ℚ) (S : Finset α) (u : α → ℚ) : Prop :=
  (∀ i, u i = 0 ∨ u i = 1) ∧
  (∀ T ⊆ S, (∑ i ∈ T, u i) ≤ p T) ∧
  ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ S, j ∉ T → w j < w i) → (∑ i ∈ T, u i) = p T

omit [Fintype α] in
/-- Process a minimum-weight element last. On every smaller subset
containing it, its last marginal is still affordable. -/
lemma chooseDay (p : Finset α → ℚ) (hp : rankLaws p) (w : α → ℚ) (S : Finset α) :
    ∃ u, fills p w S u := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,lo⟩ := exists_min_image S w h
      obtain ⟨u,hu,hcost,hsat⟩ := ih (S.erase i) (erase_ssubset hi)
      let v (j : α) := if j = i then p S - p (S.erase i) else u j
      have eq (T : Finset α) (hT : i ∉ T) : (∑ j ∈ T, v j) = ∑ j ∈ T, u j := by
        refine sum_congr rfl ?_
        intro j hj
        have ne : j ≠ i := by rintro rfl; exact hT hj
        exact if_neg ne
      have eq' (T : Finset α) (hT : i ∈ T) :
          (∑ j ∈ T, v j) = (∑ j ∈ T.erase i, u j) + (p S - p (S.erase i)) := by
        rw [← sum_erase_add T v hT, eq (T.erase i) (notMem_erase i T)]
        simp [v]
      refine ⟨v, ?_, ?_, ?_⟩
      · intro j
        by_cases e : j = i
        · subst j
          simpa only [v, if_true] using hp.2.1 S i hi
        · simpa [v, e] using hu j
      · intro T hT
        by_cases e : i ∈ T
        · rw [eq' T e]
          have hsmall := hcost _ (erase_subset_erase i hT)
          linarith [hp.2.2 T S hT i e]
        · rw [eq T e]
          exact hcost _ (subset_erase.mpr ⟨hT,e⟩)
      · intro T hT strict
        by_cases e : i ∈ T
        · have all : T = S := by
            apply Subset.antisymm hT
            intro j hj
            by_contra hj'
            exact (not_lt.mpr (lo j hj)) (strict i e j hj hj')
          rw [all, eq' S hi]
          have sat := hsat (S.erase i) (Subset.refl _) (fun _ _ _ hj hn => False.elim (hn hj))
          linarith
        · rw [eq T e]
          exact hsat T (subset_erase.mpr ⟨hT,e⟩) (fun a ha b hb =>
            strict a ha b (mem_of_mem_erase hb))
    · rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨fun _ => 0, fun _ => Or.inl rfl, ?_, ?_⟩
      · intro T hT
        rw [subset_empty.mp hT]
        simp [hp.1]
      · intro T hT _
        rw [subset_empty.mp hT]
        simp [hp.1]

/-- Daily selections can be made before seeing future demands. -/
theorem greedy_exists (laws : ∀ t, rankLaws (r t)) :
    ∃ y, (∀ t i, y t i = 0 ∨ y t i = 1) ∧ feasible r y ∧ strictPrefixes r x y := by
  choose take ht using fun (t : ℕ) (w : α → ℚ) => chooseDay (r t) (laws t) w univ
  let state : ℕ → α → ℚ := Nat.rec (fun _ => 0)
    (fun t z i => z i + (x t i - take t (fun j => z j + x t j) i))
  let y (t : ℕ) := take t (fun i => state t i + x t i)
  have zd (t : ℕ) (i : α) : deficit x y t i = state t i := by
    induction t with
    | zero => simp [deficit, state]
    | succ t ih =>
      unfold deficit at *
      rw [sum_range_succ, ih]
  have prop (t : ℕ) : fills (r t) (fun i => deficit x y t i + x t i) univ (y t) := by
    simp only [zd]
    exact ht t _
  refine ⟨y, fun t => (prop t).1, ⟨fun t S => (prop t).2.1 S (subset_univ _), ?_⟩, ?_, ?_⟩
  · intro t
    exact (prop t).2.2 _ (subset_univ _) (fun _ _ _ hj hn => False.elim (hn hj))
  · intro t i
    rcases (prop t).1 i with h | h <;> rw [h] <;> norm_num
  · intro t S h
    exact (prop t).2.2 S (subset_univ _) (fun i hi j _ => h i hi j)

/-- A cut criterion for integral, irrevocable online choices, even when
the desired increments are infeasible on individual days. -/
theorem interval_test (laws : ∀ t, rankLaws (r t)) :
    (∃ y, (∀ t i, y t i = 0 ∨ y t i = 1) ∧ feasible r y ∧ tracks x y) ↔
      ∃ D, allowance r x D := by
  constructor
  · rintro ⟨u,_,ok,h⟩
    exact necessary r x u ok h
  · intro h
    obtain ⟨u,unit,ok,rule⟩ := greedy_exists r x laws
    exact ⟨u,unit,ok,(same_obstruction r x u ok rule).1.mpr h⟩

end Streams17
