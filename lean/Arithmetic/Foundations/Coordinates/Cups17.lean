import Arithmetic.Foundations.Coordinates.Streams17
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Greedy service with discarded unused capacity. Time t is the state after
rounds 0 through t-1. No bound on the total unused capacity is assumed.
The proofs use rational data on an arbitrary finite ground type.
-/
namespace Cups17

open Finset Streams17

variable {α : Type*}
variable (r : ℕ → Finset α → ℚ) (x y : ℕ → α → ℚ)

/-- The post-service contents of each cup, starting empty. -/
def contents : ℕ → α → ℚ :=
  Nat.rec (fun _ => 0) (fun t c i => max 0 (c i + x t i - y t i))

lemma update (t : ℕ) (i : α) :
    contents x y (t+1) i = max 0 (contents x y t i + x t i - y t i) := rfl

lemma nonnegative (t : ℕ) (i : α) : 0 ≤ contents x y t i := by
  cases t with
  | zero => exact le_rfl
  | succ t => rw [update]; exact le_max_left _ _

def bounded : Prop :=
  ∃ R : ℚ, 0 ≤ R ∧ ∀ t i, contents x y t i ≤ R

/-- Only one side of the interval condition from Streams17 is needed. -/
def intervals (D : ℚ) : Prop :=
  0 ≤ D ∧ ∀ a t : ℕ, a ≤ t → ∀ S, -D ≤ excess r x t S - excess r x a S

/-- Greedy is expressed by saturation of strict prefixes of the weights
before service. This hypothesis admits any tie resolution. -/
def greedy : Prop :=
  (∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) ∧
  ∀ t S, (∀ i ∈ S, ∀ j ∉ S, contents x y t j + x t j < contents x y t i + x t i) →
    (∑ i ∈ S, y t i) = r t S

lemma correction_bounds {D : ℚ} (h : intervals r x D) (t : ℕ) (S : Finset α) :
    -D ≤ correction r x t S ∧ correction r x t S ≤ 0 := by
  unfold correction
  constructor
  · rw [le_sub_comm]
    apply sup'_le
    intro a ha
    have ha' : a ≤ t := by simp only [mem_range] at ha ⊢; omega
    linarith [h.2 a t ha' S]
  · exact sub_nonpos.mpr (le_sup' (f := fun b => excess r x b S)
      (show t ∈ range (t+1) by simp))

/-- On a positive, separated set clipping does not change the update,
and exact service compensates for the change in the correction.
For the full ground set the separation hypothesis is vacuous. -/
lemma positive_step (rule : greedy r x y) (t : ℕ) (S : Finset α)
    (pos : ∀ i ∈ S, 0 < contents x y (t+1) i)
    (gap : ∀ i ∈ S, ∀ j ∉ S, contents x y (t+1) j + 1 < contents x y (t+1) i) :
    (∑ i ∈ S, contents x y (t+1) i) + correction r x (t+1) S ≤
      (∑ i ∈ S, contents x y t i) + correction r x t S := by
  have exact_step (i : α) (hi : i ∈ S) :
      contents x y (t+1) i = contents x y t i + x t i - y t i := by
    have z := pos i hi
    rw [update, lt_max_iff] at z
    rw [update, max_eq_right (z.resolve_left (lt_irrefl _)).le]
  have hits : (∑ i ∈ S, y t i) = r t S := by
    apply rule.2
    intro i hi j hj
    have ij := gap i hi j hj
    have lower : contents x y t j + x t j - y t j ≤ contents x y (t+1) j :=
      le_max_right _ _
    linarith [exact_step i hi, (rule.1 t i).1, (rule.1 t j).2]
  rw [sum_congr rfl exact_step, sum_sub_distrib, sum_add_distrib, hits]
  linarith [corrected_step r x t S]

/-- The comparison curve for clipped service on m cups. -/
def ceiling (D : ℚ) (m j : ℕ) : ℚ :=
  (D + 1/2) * j * (2*(m : ℚ) - j - 1) + D*j

lemma curvature (D : ℚ) (m j : ℕ) (hj : 0 < j) :
    2 * ceiling D m j - ceiling D m (j-1) - ceiling D m (j+1) = 1 + 2*D := by
  unfold ceiling
  rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  ring

lemma increment (D : ℚ) (m j : ℕ) (hj : 0 < j) :
    ceiling D m j - ceiling D m (j-1) = (1 + 2*D) * ((m : ℚ) - j) + D := by
  unfold ceiling
  rw [Nat.cast_sub hj, Nat.cast_one]
  ring

lemma step_lower {D : ℚ} (h : 0 ≤ D) (m j : ℕ) (hj : 0 < j) (le : j ≤ m) :
    D ≤ ceiling D m j - ceiling D m (j-1) := by
  rw [increment D m j hj]
  have le' : (j : ℚ) ≤ m := by exact_mod_cast le
  exact le_add_of_nonneg_left (mul_nonneg (by linarith) (sub_nonneg.mpr le'))

lemma ceiling_nonneg {D : ℚ} (h : 0 ≤ D) (m j : ℕ) (le : j ≤ m) :
    0 ≤ ceiling D m j := by
  induction j with
  | zero => simp [ceiling]
  | succ j ih =>
    have step := step_lower h m (j+1) (by omega) le
    rw [Nat.add_sub_cancel] at step
    linarith [ih (by omega)]

variable [Fintype α]

/-- A bounded schedule of any kind forces the interval condition. -/
theorem necessary (ok : feasible r y) (hb : bounded x y) : ∃ D, intervals r x D := by
  obtain ⟨R,hR,bound⟩ := hb
  refine ⟨Fintype.card α * R, mul_nonneg (Nat.cast_nonneg _) hR, ?_⟩
  intro a t hat S
  have grow : Monotone (fun s => (∑ i ∈ S, contents x y s i) + excess r x s S) := by
    apply monotone_nat_of_le_succ
    intro s
    dsimp
    have hstep : (∑ i ∈ S, (contents x y s i + x s i - y s i)) ≤
        ∑ i ∈ S, contents x y (s+1) i :=
      sum_le_sum fun _ _ => le_max_right _ _
    rw [sum_sub_distrib, sum_add_distrib] at hstep
    rw [step_excess]
    linarith [ok.1 s S]
  have inc := grow hat
  dsimp at inc
  have hi := sum_le_sum (s := S) (fun i _ => bound t i)
  rw [sum_const, nsmul_eq_mul] at hi
  have lo : 0 ≤ ∑ i ∈ S, contents x y a i := sum_nonneg fun i _ => nonnegative x y a i
  have hcard : (S.card : ℚ) ≤ Fintype.card α := by exact_mod_cast card_le_univ S
  linarith [mul_le_mul_of_nonneg_right hcard hR]

variable [DecidableEq α]

/-- Deletion of any empty cup costs at most D in the correction. At
the right boundary the comparison curve pays exactly that much. -/
lemma empty_cup {D : ℚ} (h : intervals r x D) (t : ℕ) (A : Finset α)
    (i : α) (hi : i ∈ A) (empty : contents x y t i = 0) :
    (∑ a ∈ A, contents x y t a) + correction r x t A -
        ceiling D (Fintype.card α) A.card ≤
      (∑ a ∈ A.erase i, contents x y t a) + correction r x t (A.erase i) -
        ceiling D (Fintype.card α) (A.erase i).card := by
  rw [card_erase_of_mem hi]
  have del := sum_erase_add A (contents x y t) hi
  have step := step_lower h.1 _ _ (card_pos.mpr ⟨i,hi⟩) (card_le_univ A)
  linarith [(correction_bounds r x h t A).2, (correction_bounds r x h t (A.erase i)).1]

/-- A positive maximum descends to a smaller maximizer either by
deleting an empty cup or by a two-neighbour comparison. -/
lemma descend (f : Finset α → ℚ) (zero : f ∅ ≤ 0)
    (bend : ∀ S, 0 < f S → ∃ i ∈ S, f S ≤ f (S.erase i) ∨
      ∃ j ∉ S, 2 * f S ≤ f (S.erase i) + f (insert j S)) :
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
        obtain ⟨i, hi, step⟩ := bend S (by linarith)
        apply ih (S.erase i) (by rw [card_erase_of_mem hi, hs]; omega)
        rcases step with step | ⟨j,_,step⟩
        · linarith [high (S.erase i)]
        · linarith [high (S.erase i), high (insert j S)]
    exact down A.card A rfl rfl
  exact fun S => (high S).trans a

theorem corrected_bound {D : ℚ} (h : intervals r x D) (rule : greedy r x y)
    (t : ℕ) (S : Finset α) :
    (∑ i ∈ S, contents x y t i) + correction r x t S ≤
      ceiling D (Fintype.card α) S.card := by
  induction t generalizing S with
  | zero =>
    have b := (correction_bounds r x h 0 S).2
    have z : ∀ i, contents x y 0 i = 0 := fun _ => rfl
    simp only [z, sum_const_zero, zero_add]
    exact b.trans (ceiling_nonneg h.1 _ _ (card_le_univ S))
  | succ t ih =>
    let f (A : Finset α) :=
      (∑ i ∈ A, contents x y (t+1) i) + correction r x (t+1) A -
        ceiling D (Fintype.card α) A.card
    have zero : f ∅ ≤ 0 := by
      simpa [f, ceiling] using (correction_bounds r x h (t+1) ∅).2
    apply sub_nonpos.mp
    apply descend f zero
    intro A pos
    by_cases allpos : ∀ i ∈ A, 0 < contents x y (t+1) i
    · by_cases cut : ∀ i ∈ A, ∀ j ∉ A, contents x y (t+1) j + 1 < contents x y (t+1) i
      · have b := (positive_step r x y rule t A allpos cut).trans (ih A)
        exact False.elim ((not_lt.mpr (sub_nonpos.mpr b)) pos)
      push_neg at cut
      obtain ⟨i, hi, j, hj, ij⟩ := cut
      refine ⟨i, hi, Or.inr ⟨j, hj, ?_⟩⟩
      have p := curvature D (Fintype.card α) A.card (card_pos.mpr ⟨i,hi⟩)
      have del := sum_erase_add A (contents x y (t+1)) hi
      dsimp [f]
      rw [card_erase_of_mem hi, card_insert_of_notMem hj, sum_insert hj]
      linarith [(correction_bounds r x h (t+1) A).2,
        (correction_bounds r x h (t+1) (A.erase i)).1,
        (correction_bounds r x h (t+1) (insert j A)).1]
    · push_neg at allpos
      obtain ⟨i,hi,hz⟩ := allpos
      exact ⟨i,hi,Or.inl (empty_cup r x y h _ A i hi (le_antisymm hz (nonnegative x y _ _)))⟩

/-- The simultaneous bound for every subset, including the full set. -/
theorem cup_bound {D : ℚ} (h : intervals r x D) (rule : greedy r x y)
    (t : ℕ) (S : Finset α) :
    (∑ i ∈ S, contents x y t i) ≤ ceiling D (Fintype.card α) S.card + D := by
  linarith [corrected_bound r x y h rule t S, (correction_bounds r x h t S).1]

theorem single_bound {D : ℚ} (h : intervals r x D) (rule : greedy r x y)
    (t : ℕ) (i : α) :
    contents x y t i ≤ (Fintype.card α : ℚ) - 1 + 2 * Fintype.card α * D := by
  have s := cup_bound r x y h rule t {i}
  rw [sum_singleton, card_singleton, ceiling, Nat.cast_one] at s
  linarith

theorem total_bound (h : intervals r x 0) (rule : greedy r x y) (t : ℕ) :
    (∑ i, contents x y t i) ≤ Fintype.card α * ((Fintype.card α : ℚ) - 1) / 2 := by
  have s := cup_bound r x y h rule t univ
  rw [card_univ, ceiling] at s
  linarith


section Weights

/-- Strict cuts ignore the order within ties. -/
def cut (w : α → ℚ) (S : Finset α) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, w j < w i

omit [Fintype α] [DecidableEq α] in
/-- Summation by parts over distinct weight levels. In the equality
case the difference vanishes on every strict cut. -/
lemma layers (w d : α → ℚ) (good : ∀ S, cut w S → 0 ≤ ∑ i ∈ S, d i)
    (S : Finset α) (hs : cut w S) (b : ℚ) (below : ∀ i ∈ S, b < w i) :
    0 ≤ (∑ i ∈ S, (w i - b) * d i) ∧
    ((∑ i ∈ S, (w i - b) * d i) = 0 →
      ∀ U ⊆ S, cut w U → (∑ i ∈ U, d i) = 0) := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨k,hk,least⟩ := exists_min_image S w ne
      let T := S.filter fun i => w k < w i
      have sub : T ⊆ S := filter_subset _ _
      have proper : T ⊂ S := (ssubset_iff_of_subset sub).mpr ⟨k,hk,by simp [T]⟩
      have ht : cut w T := by
        intro i hi j hj
        obtain ⟨si,wi⟩ := mem_filter.mp hi
        by_cases sj : j ∈ S
        · exact lt_of_le_of_lt (le_of_not_gt fun h => hj (mem_filter.mpr ⟨sj,h⟩)) wi
        · exact hs i si j sj
      obtain ⟨up,eq⟩ := ih T proper ht (w k) fun i hi => (mem_filter.mp hi).2
      have rest : (∑ i ∈ T, (w i - w k) * d i) = ∑ i ∈ S, (w i - w k) * d i := by
        apply sum_subset sub
        intro i si ni
        have ew := le_antisymm (le_of_not_gt fun h => ni (mem_filter.mpr ⟨si,h⟩)) (least i si)
        rw [ew, sub_self, zero_mul]
      have split : (∑ i ∈ S, (w i - b) * d i) =
          (∑ i ∈ T, (w i - w k) * d i) + (w k - b) * (∑ i ∈ S, d i) := by
        rw [rest, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [split]
      have pos := sub_pos.mpr (below k hk)
      have nn := mul_nonneg pos.le (good S hs)
      refine ⟨add_nonneg up nn, ?_⟩
      intro zero U hu hu'
      by_cases full : S ⊆ U
      · rw [Subset.antisymm hu full]
        exact (mul_eq_zero.mp (show (w k - b) * (∑ i ∈ S, d i) = 0 by linarith)).resolve_left
          pos.ne'
      · obtain ⟨j,hj,nj⟩ := not_subset.mp full
        apply eq (by linarith) U _ hu'
        intro i hi
        exact mem_filter.mpr ⟨hu hi, lt_of_le_of_lt (least j hj) (hu' i hi j nj)⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      constructor
      · simp
      · intro _ U hu _
        rw [subset_empty.mp hu, sum_empty]

omit [DecidableEq α] in
lemma weight_comparison (w u v : α → ℚ)
    (good : ∀ S, cut w S → (∑ i ∈ S, u i) ≤ ∑ i ∈ S, v i)
    (equal : (∑ i, u i) = ∑ i, v i) :
    (∑ i, w i * u i) ≤ (∑ i, w i * v i) ∧
    ((∑ i, w i * v i) ≤ (∑ i, w i * u i) →
      ∀ S, cut w S → (∑ i ∈ S, u i) = ∑ i ∈ S, v i) := by
  obtain ⟨b,below⟩ : ∃ b : ℚ, ∀ i ∈ univ, b < w i := by
    by_cases ne : (univ : Finset α).Nonempty
    · obtain ⟨k,_,hk⟩ := exists_min_image univ w ne
      exact ⟨w k - 1, fun i hi => by linarith [hk i hi]⟩
    · exact ⟨0,fun i hi => False.elim (ne ⟨i,hi⟩)⟩
  have d (S : Finset α) (hs : cut w S) : 0 ≤ ∑ i ∈ S, (v i - u i) := by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (good S hs)
  obtain ⟨nn,z⟩ := layers w (fun i => v i - u i) d univ
    (fun _ _ j hj => False.elim (hj (mem_univ j))) b below
  have rewrite_sum : (∑ i, (w i - b) * (v i - u i)) =
      (∑ i, w i * v i) - (∑ i, w i * u i) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, equal]
    ring
  rw [rewrite_sum] at nn z
  refine ⟨sub_nonneg.mp nn, ?_⟩
  intro back S hs
  have hz := z (by linarith) S (subset_univ _) hs
  rw [sum_sub_distrib] at hz
  exact (sub_eq_zero.mp hz).symm

def basis (p : Finset α → ℚ) (u : α → ℚ) : Prop :=
  (∀ i, u i = 0 ∨ u i = 1) ∧ (∀ S, (∑ i ∈ S, u i) ≤ p S) ∧ (∑ i, u i) = p univ

def best (p : Finset α → ℚ) (w u : α → ℚ) : Prop :=
  basis p u ∧ ∀ v, basis p v → (∑ i, w i * v i) ≤ ∑ i, w i * u i

/-- Exactly the maximum-weight bases saturate every strict cut. -/
theorem best_iff (p : Finset α → ℚ) (hp : rankLaws p) (w u : α → ℚ) :
    best p w u ↔ basis p u ∧ ∀ S, cut w S → (∑ i ∈ S, u i) = p S := by
  constructor
  · rintro ⟨hu,hmax⟩
    obtain ⟨v,unit,ok,sat⟩ := chooseDay p hp w univ
    have exact_v (S : Finset α) (hs : cut w S) : (∑ i ∈ S, v i) = p S :=
      sat S (subset_univ _) (fun i hi j _ => hs i hi j)
    have hv : basis p v := ⟨unit, fun S => ok S (subset_univ _),
      exact_v univ (fun _ _ j hj => False.elim (hj (mem_univ j)))⟩
    have cmp := weight_comparison w u v
      (fun S hs => (hu.2.1 S).trans_eq (exact_v S hs).symm) (hu.2.2.trans hv.2.2.symm)
    exact ⟨hu, fun S hs => (cmp.2 (hmax v hv) S hs).trans (exact_v S hs)⟩
  · rintro ⟨hu,hsat⟩
    refine ⟨hu, fun v hv => ?_⟩
    exact (weight_comparison w v u (fun S hs => (hv.2.1 S).trans_eq (hsat S hs).symm)
      (hv.2.2.trans hu.2.2.symm)).1

end Weights

/-- The pre-service weights depend only on the preceding choices
and this round's input. -/
def maximizes : Prop :=
  ∀ t, best (r t) (fun i => contents x y t i + x t i) (y t)

theorem maximum_greedy (laws : ∀ t, rankLaws (r t)) (rule : maximizes r x y) :
    greedy r x y := by
  constructor
  · intro t i
    rcases (rule t).1.1 i with h | h <;> rw [h] <;> norm_num
  · intro t S h
    exact ((best_iff _ (laws t) _ _).mp (rule t)).2 S h

/-- An online sequence of maximum-weight bases exists. -/
theorem maximum_exists (laws : ∀ t, rankLaws (r t)) :
    ∃ y, maximizes r x y := by
  choose take ht using fun (t : ℕ) (w : α → ℚ) => chooseDay (r t) (laws t) w univ
  let state : ℕ → α → ℚ := Nat.rec (fun _ => 0)
    (fun t z i => max 0 (z i + x t i - take t (fun j => z j + x t j) i))
  let y (t : ℕ) := take t (fun i => state t i + x t i)
  have eq (t : ℕ) (i : α) : contents x y t i = state t i := by
    induction t with
    | zero => rfl
    | succ t ih => rw [update, ih]
  refine ⟨y, ?_⟩
  intro t
  simp only [eq]
  apply (best_iff _ (laws t) _ _).mpr
  have hf : fills (r t) (fun i => state t i + x t i) univ (y t) := ht t _
  refine ⟨⟨hf.1, fun S => hf.2.1 S (subset_univ _), ?_⟩, ?_⟩
  · exact hf.2.2 _ (subset_univ _) (fun _ _ _ hj hn => False.elim (hn hj))
  · intro S hs
    exact hf.2.2 S (subset_univ _) (fun i hi j _ => hs i hi j)

theorem maximum_bound (laws : ∀ t, rankLaws (r t)) (rule : maximizes r x y)
    {D : ℚ} (h : intervals r x D) (t : ℕ) (S : Finset α) :
    (∑ i ∈ S, contents x y t i) ≤
      (D + 1/2) * S.card * (2*(Fintype.card α : ℚ) - S.card - 1) + D*S.card + D :=
  cup_bound r x y h (maximum_greedy r x y laws rule) t S

/-- Equivalence of bounded service, the one-sided interval test and
boundedness under every maximum-weight choice. -/
theorem interval_test (laws : ∀ t, rankLaws (r t)) :
    ((∃ u, (∀ t, basis (r t) (u t)) ∧ bounded x u) ↔ ∃ D, intervals r x D) ∧
    ((∀ u, maximizes r x u → bounded x u) ↔ ∃ D, intervals r x D) := by
  have fwd : (∃ u, (∀ t, basis (r t) (u t)) ∧ bounded x u) → ∃ D, intervals r x D := by
    rintro ⟨u,hu,hb⟩
    exact necessary r x u ⟨fun t => (hu t).2.1, fun t => (hu t).2.2⟩ hb
  have back : (∃ D, intervals r x D) → ∀ u, maximizes r x u → bounded x u := by
    rintro ⟨D,h⟩ u hu
    let C := (Fintype.card α : ℚ) - 1 + 2 * Fintype.card α * D
    exact ⟨max C 0, le_max_right _ _, fun t i =>
      (single_bound r x u h (maximum_greedy r x u laws hu) t i).trans (le_max_left _ _)⟩
  obtain ⟨u,hu⟩ := maximum_exists r x laws
  have choose_one : (∀ u, maximizes r x u → bounded x u) →
      (∃ u, (∀ t, basis (r t) (u t)) ∧ bounded x u) :=
    fun h => ⟨u, fun t => (hu t).1, h u hu⟩
  exact ⟨⟨fwd, choose_one ∘ back⟩, ⟨fwd ∘ choose_one, back⟩⟩

end Cups17

namespace Cups17

open Finset Streams17

section Sharpness

variable {α : Type*}

/-- The desired relative precision is g < 1. Any eligible pair whose
distance is smaller than g can be used. -/
def closePair (z : α → ℚ) (g : ℚ) : Prop :=
  ∃ i j, i ≠ j ∧ z i ≤ z j ∧ z j - z i < g

/-- Removing the minimum raises the guaranteed lower level by g.
At the last index add the minimum back. -/
lemma separated_sums [DecidableEq α] (z : α → ℚ) (g : ℚ)
    (sep : ¬ closePair z g) (S : Finset α) (b : ℚ) (low : ∀ i ∈ S, b ≤ z i)
    (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ b*k + g*ceiling 0 S.card k ≤ ∑ i ∈ T, z i := by
  induction S using Finset.strongInductionOn generalizing b k with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi,small⟩ := exists_min_image S z ne
      have less : (S.erase i).card = S.card - 1 := card_erase_of_mem hi
      have hcard : 1 ≤ S.card := card_pos.mpr ne
      have next (a : α) (ha : a ∈ S.erase i) : b + g ≤ z a := by
        obtain ⟨neq,mem⟩ := mem_erase.mp ha
        have dist : g ≤ z a - z i :=
          le_of_not_gt fun bad => sep ⟨i,a,neq.symm,small a mem,bad⟩
        linarith [low i hi]
      by_cases full : k = S.card
      · subst k
        obtain ⟨T,hT,eq,ok⟩ := ih _ (erase_ssubset hi) (b+g) next (S.card - 1) less.ge
        have no : i ∉ T := fun hi' => notMem_erase _ _ (hT hi')
        refine ⟨insert i T, insert_subset hi (Subset.trans hT (erase_subset _ _)),
          by rw [card_insert_of_notMem no, eq]; omega, ?_⟩
        rw [sum_insert no]
        rw [less,ceiling,Nat.cast_sub hcard,Nat.cast_one] at ok
        rw [ceiling]
        linarith [low i hi]
      · obtain ⟨T,hT,eq,ok⟩ := ih _ (erase_ssubset hi) (b+g) next k (by omega)
        refine ⟨T, Subset.trans hT (erase_subset _ _), eq, ?_⟩
        rw [less,ceiling,Nat.cast_sub hcard,Nat.cast_one] at ok
        rw [ceiling]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp ne] at hk ⊢
      simp only [card_empty, Nat.le_zero] at hk
      subst k
      exact ⟨∅, Subset.refl _, rfl, by simp [ceiling]⟩

/-- After adding equalizing amounts, one of the two tied cups is
served. Even with clipping, the square sum increases uniformly. -/
lemma pair_gain (a b g : ℚ) (ha : 0 ≤ a) (hab : a ≤ b)
    (near : b - a < g) (hg : g < 1) :
    a^2 + b^2 + (1-g)/4 ≤
      (max 0 ((a+b+1)/2-1))^2 + (max 0 ((a+b+1)/2))^2 := by
  have gain : 0 ≤ (b-a) * (1-(b-a)) := mul_nonneg (by linarith) (by linarith)
  rw [max_eq_right (show (0 : ℚ) ≤ (a+b+1)/2 by linarith)]
  by_cases clipped : (a+b+1)/2-1 ≤ 0
  · rw [max_eq_left clipped]
    have h : 0 ≤ (a+b-(b-a)) * (2-(b-a)-(a+b)) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [max_eq_right (le_of_not_ge clipped)]
    linarith

variable [DecidableEq α]

/-- A rank-one matroid whose only nonloops are i and j. -/
def pairRank (i j : α) (S : Finset α) : ℚ := if i ∈ S ∨ j ∈ S then 1 else 0

lemma pair_laws (i j : α) : rankLaws (pairRank i j) := by
  refine ⟨by simp [pairRank], ?_, ?_⟩
  · intro S k _
    by_cases h : i ∈ S ∨ j ∈ S
    · by_cases h' : i ∈ S.erase k ∨ j ∈ S.erase k <;> simp only [pairRank,h,h'] <;> norm_num
    · have h' : ¬ (i ∈ S.erase k ∨ j ∈ S.erase k) :=
        fun p => h (p.imp mem_of_mem_erase mem_of_mem_erase)
      simp only [pairRank,h,h']; norm_num
  · intro S T sub k _
    by_cases h : i ∈ S ∨ j ∈ S
    · have ht : i ∈ T ∨ j ∈ T := h.imp (@sub i) (@sub j)
      have mono : pairRank i j (S.erase k) ≤ pairRank i j (T.erase k) := by
        have es := erase_subset_erase k sub
        by_cases hs : i ∈ S.erase k ∨ j ∈ S.erase k
        · have et : i ∈ T.erase k ∨ j ∈ T.erase k := hs.imp (@es i) (@es j)
          simp only [pairRank,hs,et]; norm_num
        · unfold pairRank
          rw [if_neg hs]
          split <;> norm_num
      exact sub_le_sub (by simp [pairRank, h, ht]) mono
    · have hs : ¬ (i ∈ S.erase k ∨ j ∈ S.erase k) :=
        fun p => h (p.imp mem_of_mem_erase mem_of_mem_erase)
      by_cases ht : i ∈ T ∨ j ∈ T
      · have et : i ∈ T.erase k ∨ j ∈ T.erase k := by
          rcases ht with hi | hj
          · left
            exact mem_erase.mpr ⟨fun ik => h (Or.inl (ik.symm ▸ ‹k ∈ S›)), hi⟩
          · right
            exact mem_erase.mpr ⟨fun jk => h (Or.inr (jk.symm ▸ ‹k ∈ S›)), hj⟩
        simp only [pairRank, h, hs, ht, et]; norm_num
      · have et : ¬ (i ∈ T.erase k ∨ j ∈ T.erase k) :=
          fun p => ht (p.imp mem_of_mem_erase mem_of_mem_erase)
        simp only [pairRank, h, hs, ht, et]; norm_num

def equalize (z : α → ℚ) (i j k : α) : ℚ :=
  if k = i then (1 + (z j - z i))/2 else if k = j then (1 - (z j - z i))/2 else 0

lemma pair_legal (z : α → ℚ) (i j : α) (ne : i ≠ j) (ord : z i ≤ z j)
    (near : z j - z i < 1) :
    (∀ k, 0 ≤ equalize z i j k ∧ equalize z i j k ≤ 1) ∧
    (∀ S, (∑ k ∈ S, equalize z i j k) ≤ pairRank i j S) := by
  constructor
  · intro k
    unfold equalize
    split_ifs <;> constructor <;> linarith
  · intro S
    have hsum : (∑ k ∈ S, equalize z i j k) =
        (if i ∈ S then (1+(z j-z i))/2 else 0) +
        (if j ∈ S then (1-(z j-z i))/2 else 0) := by
      have h (k : α) : equalize z i j k =
          (if k = i then (1+(z j-z i))/2 else 0) +
          (if k = j then (1-(z j-z i))/2 else 0) := by
        by_cases e : k = i
        · subst k; simp [equalize,ne]
        · simp [equalize,e]
      simp only [h, sum_add_distrib, sum_ite_eq']
    rw [hsum]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pairRank,hi,hj] <;> linarith

variable [Fintype α]

lemma pair_only (i j : α) (u : α → ℚ) (hu : basis (pairRank i j) u)
    (k : α) (ki : k ≠ i) (kj : k ≠ j) : u k = 0 := by
  have h := hu.2.1 {k}
  simp [pairRank,ki.symm,kj.symm] at h
  rcases hu.1 k with e | e
  · exact e
  · linarith

lemma sum_two (i j : α) (ne : i ≠ j) (f : α → ℚ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : (∑ a, f a) = f i + f j := by
  rw [← sum_pair ne]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  exact hf k (by rintro rfl; simp at hk) (by rintro rfl; simp at hk)

lemma pair_total (i j : α) (ne : i ≠ j) (u : α → ℚ) (hu : basis (pairRank i j) u) :
    u i + u j = 1 := by
  rw [← sum_two i j ne u (pair_only i j u hu),hu.2.2]
  simp [pairRank]

omit [Fintype α] in
lemma tied (z : α → ℚ) (i j : α) (ne : i ≠ j) :
    z i + equalize z i j i = (z i + z j + 1)/2 ∧
    z j + equalize z i j j = (z i + z j + 1)/2 := by
  simp [equalize,ne.symm]
  constructor <;> ring

lemma pair_best (z : α → ℚ) (i j : α) (ne : i ≠ j)
    (u : α → ℚ) (hu : basis (pairRank i j) u) :
    best (pairRank i j) (fun k => z k + equalize z i j k) u := by
  have value (v : α → ℚ) (hv : basis (pairRank i j) v) :
      (∑ k, (z k + equalize z i j k) * v k) = (z i + z j + 1)/2 := by
    rw [sum_two i j ne _ (fun k ki kj => by rw [pair_only i j v hv k ki kj, mul_zero])]
    rw [(tied z i j ne).1, (tied z i j ne).2, ← mul_add, pair_total i j ne v hv, mul_one]
  exact ⟨hu,fun v hv => (value v hv).le.trans (value u hu).ge⟩

def energy (z : α → ℚ) : ℚ := ∑ i, (z i)^2

lemma pair_energy (z : α → ℚ) (hz : ∀ i, 0 ≤ z i) (i j : α) (ne : i ≠ j)
    (ord : z i ≤ z j) (g : ℚ) (near : z j - z i < g) (hg : g < 1)
    (u : α → ℚ) (hu : basis (pairRank i j) u) :
    energy z + (1-g)/4 ≤ energy (fun k => max 0 (z k + equalize z i j k - u k)) := by
  let v := fun k => max 0 (z k + equalize z i j k - u k)
  have out (k : α) (ki : k ≠ i) (kj : k ≠ j) : (v k)^2 - (z k)^2 = 0 := by
    simp [v,equalize,ki,kj,pair_only i j u hu k ki kj, max_eq_right (hz k)]
  have d := sum_two i j ne (fun k => (v k)^2 - (z k)^2) out
  rw [sum_sub_distrib] at d
  have change : energy v - energy z = (v i)^2 - (z i)^2 + ((v j)^2 - (z j)^2) := d
  have gain := pair_gain (z i) (z j) g (hz i) ord near hg
  have total := pair_total i j ne u hu
  change energy z + (1-g)/4 ≤ energy v
  have vi : v i = max 0 ((z i + z j + 1)/2 - u i) := by dsimp [v]; rw [(tied z i j ne).1]
  have vj : v j = max 0 ((z i + z j + 1)/2 - u j) := by dsimp [v]; rw [(tied z i j ne).2]
  rw [vi,vj] at change
  rcases hu.1 i with h | h
  · rw [h, show u j = 1 by linarith, sub_zero] at change
    linarith
  · rw [h, show u j = 0 by linarith, sub_zero] at change
    linarith

lemma closest (z : α → ℚ) (h : closePair z 1) :
    ∃ i j, i ≠ j ∧ z i ≤ z j ∧ ∀ g, closePair z g → z j - z i < g := by
  let P := (univ ×ˢ univ : Finset (α × α)).filter fun a => a.1 ≠ a.2 ∧ z a.1 ≤ z a.2
  have mem (i j : α) (ne : i ≠ j) (ord : z i ≤ z j) : (i,j) ∈ P := by simp [P,ne,ord]
  obtain ⟨i,j,ne,ord,_⟩ := h
  obtain ⟨⟨a,b⟩,hp,minimal⟩ := exists_min_image P (fun a => z a.2 - z a.1)
    ⟨(i,j),mem i j ne ord⟩
  obtain ⟨_,hne,le⟩ := mem_filter.mp hp
  refine ⟨a,b,hne,le,?_⟩
  rintro g ⟨c,d,cd,ord',near⟩
  exact lt_of_le_of_lt (minimal (c,d) (mem c d cd ord')) near

/-- One move specifies a matroid and a legal input independently of the
server's response. All possible bases tie and force the stated gain. -/
def move (z : α → ℚ) (p : Finset α → ℚ) (a : α → ℚ) : Prop :=
  rankLaws p ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ S, (∑ i ∈ S, a i) ≤ p S) ∧
  ∀ u, basis p u → best p (fun i => z i + a i) u ∧
    ∀ g, g < 1 → closePair z g → (∀ i, 0 ≤ z i) →
      energy z + (1-g)/4 ≤ energy (fun i => max 0 (z i + a i - u i))

theorem move_exists (z : α → ℚ) : ∃ p a, move z p a := by
  by_cases h : closePair z 1
  · obtain ⟨i,j,ne,ord,minimal⟩ := closest z h
    obtain ⟨unit,legal⟩ := pair_legal z i j ne ord (minimal 1 h)
    exact ⟨pairRank i j, equalize z i j, pair_laws i j, unit, legal,
      fun u hu => ⟨pair_best z i j ne u hu, fun g hg near hz =>
        pair_energy z hz i j ne ord g (minimal g near) hg u hu⟩⟩
  · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · simp [rankLaws]
    · intro i; norm_num
    · intro S; simp
    · intro u hu
      have zeros (v : α → ℚ) (hv : basis (fun _ => 0) v) (i : α) : v i = 0 := by
        have hv' := hv.2.1 {i}
        rw [sum_singleton] at hv'
        rcases hv.1 i with e | e
        · exact e
        · linarith
      refine ⟨⟨hu,?_⟩,?_⟩
      · intro v hv
        simp [zeros u hu,zeros v hv]
      · rintro g hg ⟨i,j,ne,ord,near⟩
        exact False.elim (h ⟨i,j,ne,ord,near.trans hg⟩)

omit [Fintype α] [DecidableEq α] in
lemma independent_intervals (r : ℕ → Finset α → ℚ) (x : ℕ → α → ℚ)
    (legal : ∀ t S, (∑ i ∈ S, x t i) ≤ r t S) : intervals r x 0 := by
  refine ⟨le_rfl,?_⟩
  intro a t hat S
  have grow : Monotone (fun s => excess r x s S) := by
    apply monotone_nat_of_le_succ
    intro s
    dsimp
    rw [step_excess]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (legal s S))
  rw [neg_zero]
  exact sub_nonneg.mpr (grow hat)

/-- With inputs in the independent set polytope, the total fill after
any number of rounds is at most m(m-1)/2. -/
theorem independent_total (r : ℕ → Finset α → ℚ) (x y : ℕ → α → ℚ)
    (laws : ∀ t, rankLaws (r t)) (legal : ∀ t S, (∑ i ∈ S, x t i) ≤ r t S)
    (rule : maximizes r x y) (t : ℕ) :
    (∑ i, contents x y t i) ≤ Fintype.card α * ((Fintype.card α : ℚ) - 1) / 2 :=
  total_bound r x y (independent_intervals r x legal) (maximum_greedy r x y laws rule) t

/-- The sequence of daily inputs is determined by the state at the
beginning of each day. The service sequence may resolve all choices. -/
def play (p : (α → ℚ) → Finset α → ℚ) (a : (α → ℚ) → α → ℚ)
    (x y : ℕ → α → ℚ) : Prop :=
  ∀ t, x t = a (contents x y t) ∧ basis (p (contents x y t)) (y t)

lemma play_exists (p : (α → ℚ) → Finset α → ℚ) (a : (α → ℚ) → α → ℚ)
    (strategy : ∀ z, move z (p z) (a z)) :
    ∃ x y, play p a x y := by
  have has (z : α → ℚ) : ∃ u, basis (p z) u := by
    obtain ⟨u,unit,legal,sat⟩ := chooseDay (p z) (strategy z).1 z univ
    exact ⟨u,unit, fun S => legal S (subset_univ _),
      sat _ (subset_univ _) (fun _ _ _ hj hn => False.elim (hn hj))⟩
  choose take ht using has
  let state : ℕ → α → ℚ := Nat.rec (fun _ => 0)
    (fun _ z i => max 0 (z i + a z i - take z i))
  let x (t : ℕ) := a (state t)
  let y (t : ℕ) := take (state t)
  have eq (t : ℕ) : contents x y t = state t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      rw [update, ih]
  refine ⟨x,y,?_⟩
  intro t
  rw [eq]
  exact ⟨rfl,ht _⟩

/-- Bounded energy precludes a fixed positive gain at every step. -/
private lemma small_step (E : ℕ → ℚ) (C : ℚ) (bound : ∀ t, E t ≤ C)
    (δ : ℚ) (hδ : 0 < δ) :
    ∃ t, E (t+1) < E t + δ := by
  by_contra! grow
  have h (t : ℕ) : E 0 + t * δ ≤ E t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.cast_succ]; linarith [grow t]
  obtain ⟨t,ht⟩ := exists_nat_gt ((C-E 0)/δ)
  have inc := (div_lt_iff₀ hδ).mp ht
  linarith [bound t, h t]

theorem sharp_run (p : (α → ℚ) → Finset α → ℚ) (a : (α → ℚ) → α → ℚ)
    (strategy : ∀ z, move z (p z) (a z)) (x y : ℕ → α → ℚ) (run : play p a x y)
    (g : ℚ) (hg : g < 1) :
    ∃ t, ∀ k ≤ Fintype.card α, ∃ S : Finset α, S.card = k ∧
      g*ceiling 0 (Fintype.card α) k ≤ ∑ i ∈ S, contents x y t i := by
  let r (t : ℕ) := p (contents x y t)
  have laws (t : ℕ) : rankLaws (r t) := (strategy _).1
  have legal (t : ℕ) (S : Finset α) : (∑ i ∈ S, x t i) ≤ r t S := by
    rw [(run t).1]
    exact (strategy _).2.2.1 S
  have rule : maximizes r x y := by
    intro t
    rw [(run t).1]
    exact ((strategy _).2.2.2 _ (run t).2).1
  have bound (t : ℕ) :
      energy (contents x y t) ≤ Fintype.card α * (Fintype.card α : ℚ)^2 := by
    have small (i : α) : (contents x y t i)^2 ≤ (Fintype.card α : ℚ)^2 := by
      apply (sq_le_sq₀ (nonnegative x y t i) (Nat.cast_nonneg _)).mpr
      have up := single_bound r x y (independent_intervals r x legal)
        (maximum_greedy r x y laws rule) t i
      linarith
    unfold energy
    have summed := sum_le_sum (s := univ) (fun i _ => small i)
    rw [sum_const,card_univ,nsmul_eq_mul] at summed
    exact summed
  obtain ⟨t,ht⟩ := small_step (fun t => energy (contents x y t)) _ bound
    ((1-g)/4) (by linarith)
  have sep : ¬ closePair (contents x y t) g := by
    intro near
    have gain := ((strategy _).2.2.2 _ (run t).2).2 g hg near (nonnegative x y t)
    have eq : contents x y (t+1) = fun i =>
        max 0 (contents x y t i + a (contents x y t) i - y t i) := by
      funext i
      rw [update, (run t).1]
    rw [eq] at ht
    exact (not_lt.mpr gain) ht
  refine ⟨t,?_⟩
  intro k hk
  obtain ⟨S,_,size,ok⟩ := separated_sums (contents x y t) g sep univ 0
    (fun i _ => nonnegative x y t i) k (by simpa using hk)
  exact ⟨S,size,by simpa using ok⟩

/-- One adaptive adversary works for every desired precision. Its input
is a legal fractional independent vector each round. Against every
sequence of bases the same time witnesses all cardinalities at once. -/
theorem simultaneous_sharpness (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ (p : (α → ℚ) → Finset α → ℚ) (a : (α → ℚ) → α → ℚ),
      (∀ z, rankLaws (p z) ∧ (∀ i, 0 ≤ a z i ∧ a z i ≤ 1) ∧
        ∀ S, (∑ i ∈ S, a z i) ≤ p z S) ∧
      (∃ x y, play p a x y) ∧
      ∀ x y, play p a x y → ∀ g : ℚ, g < 1 → ∃ t, ∀ k ≤ Fintype.card α,
        ∃ S : Finset α, S.card = k ∧
          g * ceiling 0 (Fintype.card α) k ≤ ∑ i ∈ S, contents x y t i := by
  choose p a h using (move_exists (α := α))
  exact ⟨p,a,fun z => ⟨(h z).1, (h z).2.1, (h z).2.2.1⟩,
    play_exists p a h, sharp_run p a h⟩

end Sharpness
end Cups17
