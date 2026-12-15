import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Comparing independent edges with a union of stars

A trial either inserts a specified group of edges or does nothing. The recursion
below is expectation under independent trials. The same edge can occur in more
than one group. No invariance of the objective under permutations is assumed.
-/
namespace Stars23

variable {E : Type*} [DecidableEq E]
abbrev Edges (E : Type*) := Finset E
abbrev Objective (E : Type*) := Finset E → ℝ

def Diminishing (f : Objective E) : Prop :=
  ∀ T A B, f T + f (T ∪ A ∪ B) ≤ f (T ∪ A) + f (T ∪ B)

def toss (p : ℝ) (A : Edges E) (f : Objective E) : Objective E :=
  fun T => (1-p) * f T + p * f (T ∪ A)

def trials (p : ℝ) (L : List (Edges E)) (f : Objective E) : Objective E :=
  L.foldr (toss p) f

def joined (L : List (Edges E)) : Edges E := L.foldr (· ∪ ·) ∅

def twice (L : List (Edges E)) := L.flatMap fun A => [A, A]

variable {p : ℝ} {f g : Objective E}

@[simp] lemma trials_nil : trials p [] f = f := rfl

lemma trials_cons (A : Edges E) (L : List (Edges E)) :
    trials p (A :: L) f = toss p A (trials p L f) := rfl

lemma trials_append (L R : List (Edges E)) :
    trials p (L ++ R) f = trials p L (trials p R f) := by
  simp [trials]

lemma toss_mono (hp : 0 ≤ p) (hq : p ≤ 1) (A : Edges E) (h : f ≤ g) :
    toss p A f ≤ toss p A g := by
  intro T
  exact add_le_add (mul_le_mul_of_nonneg_left (h T) (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left (h (T ∪ A)) hp)

lemma toss_sub (hp : 0 ≤ p) (hq : p ≤ 1) (A : Edges E) (hf : Diminishing f) :
    Diminishing (toss p A f) := by
  intro T B C
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (hf T B C) (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left (hf (T ∪ A) B C) hp)
  have e₁ : T ∪ B ∪ C ∪ A = T ∪ A ∪ B ∪ C := by ac_rfl
  have e₂ : T ∪ B ∪ A = T ∪ A ∪ B := by ac_rfl
  have e₃ : T ∪ C ∪ A = T ∪ A ∪ C := by ac_rfl
  simp only [toss, e₁, e₂, e₃]
  linarith only [h]

lemma trials_sub (hp : 0 ≤ p) (hq : p ≤ 1) (L : List (Edges E))
    (hf : Diminishing f) : Diminishing (trials p L f) := by
  induction L with
  | nil => exact hf
  | cons A _ ih => exact toss_sub hp hq A ih

lemma exchange (p : ℝ) (A B : Edges E) :
    toss p A (toss p B f) = toss p B (toss p A f) := by
  funext T
  have e : T ∪ A ∪ B = T ∪ B ∪ A := by ac_rfl
  simp only [toss, e]
  ring

lemma trials_perm {L R : List (Edges E)} (h : L.Perm R) :
    trials p L f = trials p R f := by
  induction h with
  | nil => rfl
  | cons A _ ih => rw [trials_cons, trials_cons, ih]
  | swap A B l => exact exchange p B A
  | trans _ _ ih jh => exact ih.trans jh

/-- Replacing two independent coins by a common one. -/
lemma combine (hp : 0 ≤ p) (hq : p ≤ 1) (A B : Edges E) (hf : Diminishing f) :
    toss p (A ∪ B) f ≤ toss p A (toss p B f) := by
  intro T
  have h := mul_le_mul_of_nonneg_left (hf T A B)
    (mul_nonneg hp (sub_nonneg.mpr hq))
  simp only [toss, ← Finset.union_assoc]
  linarith only [h]

lemma one_group (hp : 0 ≤ p) (hq : p ≤ 1) (L : List (Edges E)) (hf : Diminishing f) :
    toss p (joined L) f ≤ trials p L f := by
  induction L with
  | nil =>
    intro T
    simp only [joined, List.foldr_nil, trials_nil, toss, Finset.union_empty]
    exact le_of_eq (by ring)
  | cons A l ih =>
    exact (combine hp hq A (joined l) hf).trans (toss_mono hp hq A ih)

theorem merge (hp : 0 ≤ p) (hq : p ≤ 1) (hf : Diminishing f)
    (L : List (List (Edges E))) :
    trials p (L.map joined) f ≤ trials p L.flatten f := by
  induction L with
  | nil => exact le_rfl
  | cons A l ih =>
    rw [List.map_cons, List.flatten_cons, trials_cons, trials_append]
    exact (toss_mono hp hq (joined A) ih).trans
      (one_group hp hq A (trials_sub hp hq l.flatten hf))

lemma two_ends (p : ℝ) (A : Edges E) (f : Objective E) :
    toss p A (toss p A f) = toss (1-(1-p)^2) A f := by
  funext T
  simp only [toss, Finset.union_assoc, Finset.union_idempotent]
  ring

theorem endpoint_trials (p : ℝ) (L : List (Edges E)) (f : Objective E) :
    trials p (twice L) f = trials (1-(1-p)^2) L f := by
  induction L with
  | nil => rfl
  | cons A l ih =>
    change toss p A (toss p A (trials p (twice l) f)) = toss (1-(1-p)^2) A _
    rw [two_ends, ih]
    rfl

/-- Each edge has two ends. The left expectation uses one coin per vertex,
and the right one independent coin per edge. -/
theorem stars (hp : 0 ≤ p) (hq : p ≤ 1) (hf : Diminishing f)
    (L : List (List (Edges E))) (edges : List (Edges E))
    (incidence : L.flatten.Perm (twice edges)) :
    trials p (L.map joined) f ≤ trials (1-(1-p)^2) edges f := by
  have h := merge hp hq hf L
  rwa [trials_perm incidence, endpoint_trials] at h

/-- The usual two set inequalities for rank give the hypothesis used above. -/
theorem rank_sub (mon : Monotone f)
    (sub : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) : Diminishing f := by
  intro T A B
  have h : T ⊆ (T ∪ A) ∩ (T ∪ B) :=
    Finset.subset_inter (Finset.subset_union_left) (Finset.subset_union_left)
  have j : T ∪ A ∪ (T ∪ B) = T ∪ A ∪ B := by
    ext i
    simp only [Finset.mem_union]
    tauto
  have e := sub (T ∪ A) (T ∪ B)
  rw [j] at e
  exact (add_le_add_right (mon h) _).trans e

/-- Expectation of w on a binomial count, defined by exposing the first coin. -/
def bin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, w => w 0
  | n+1, w => (1-p) * bin p n w + p * bin p n (fun j => w (j+1))

lemma eval_count (p : ℝ) (L : List (Edges E)) (T : Edges E) (w : ℕ → ℝ)
    (hw : ∀ R, R.Sublist L → f (T ∪ joined R) = w R.length) :
    trials p L f T = bin p L.length w := by
  induction L generalizing T w with
  | nil => simpa [joined, bin] using hw [] .slnil
  | cons A L ih =>
    rw [trials_cons, List.length_cons, bin]
    unfold toss
    have absent : ∀ R, R.Sublist L → f (T ∪ joined R) = w R.length :=
      fun R hr => hw R (hr.cons A)
    have present : ∀ R, R.Sublist L →
        f (T ∪ A ∪ joined R) = w (R.length+1) := by
      intro R hr
      rw [Finset.union_assoc]
      exact hw (A::R) (hr.cons₂ A)
    rw [ih _ _ absent, ih _ (fun j => w (j+1)) present]

/-- The star rank profile supplies an explicit binomial lower bound. -/
theorem binomial_bound (hp : 0 ≤ p) (hq : p ≤ 1) (hf : Diminishing f)
    (L : List (List (Edges E))) (edges : List (Edges E))
    (incidence : L.flatten.Perm (twice edges)) (w : ℕ → ℝ)
    (hw : ∀ R, R.Sublist (L.map joined) → f (joined R) = w R.length) :
    bin p L.length w ≤ trials (1-(1-p)^2) edges f ∅ := by
  have h := stars hp hq hf L edges incidence ∅
  have j : ∀ R, R.Sublist (L.map joined) → f (∅ ∪ joined R) = w R.length := by
    simpa using hw
  rwa [eval_count p _ _ w j, List.length_map] at h

end Stars23
