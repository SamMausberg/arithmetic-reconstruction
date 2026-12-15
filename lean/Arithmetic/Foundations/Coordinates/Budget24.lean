import Arithmetic.Foundations.Coordinates.Thresholds24

/-!
# The two dimension budgets in ED §7

At position i = h - 2 an upward unit costs 3i + 5 and a downward
unit 3i + 1. A constant row is made of units at zero. The cost is
an upper bound, so we can leave dimension unused.
-/

namespace Budget24
open Thresholds24

def price (z : ℤ) : ℤ := if 0 ≤ z then 5*z else -z

/-- `signed = false` allows only upward steps. -/
inductive Paid (signed : Bool) : ℤ → Row → Prop
  | constant (z : ℤ) (allowed : signed = true ∨ 0 ≤ z) :
      Paid signed (price z) (fun _ => z)
  | up {c : ℤ} {x : Row} (i : ℕ) (hx : Paid signed c x) :
      Paid signed (c + 3*i + 5) (fun j => x j + if i ≤ j then 1 else 0)
  | down {c : ℤ} {x : Row} (i : ℕ) (yes : signed = true) (hx : Paid signed c x) :
      Paid signed (c + 3*i + 1) (fun j => x j - if i ≤ j then 1 else 0)

def feasible (signed : Bool) (n : ℕ) (x : Row) : Prop :=
  ∃ c ≤ (n : ℤ), Paid signed c x

def width (signed : Bool) (n : ℕ) (t : ℤ) : ℕ :=
  if signed = true ∨ 0 ≤ t
  then ((n : ℤ) + 3 - (if 0 ≤ t then 5*(t+1) else -t)).toNat / 3
  else 0

variable {d : Bool} {c : ℤ} {x : Row} {n : ℕ}

private theorem bounds (hx : Paid d c x) (j : ℕ) :
    5*x j ≤ c ∧ -x j ≤ c ∧ (d = true ∨ 0 ≤ x j) := by
  induction hx with
  | constant z h =>
    simp only
    exact ⟨by unfold price; split <;> omega, by unfold price; split <;> omega, h⟩
  | up i _ ih =>
    simp only
    rcases ih.2.2 with e | e
    · exact ⟨by split <;> omega, by split <;> omega, Or.inl e⟩
    · split_ifs <;> omega
  | down i yes _ ih =>
    simp only
    exact ⟨by split <;> omega, by split <;> omega, Or.inl yes⟩

/-- One jump at i pays the surcharge 3i in addition to the cost
of reaching *any* level of the row. -/
private theorem surcharge (hx : Paid d c x) (i j : ℕ) (change : x (i+1) ≠ x i) :
    5*x j + 3*((i : ℤ)+1) ≤ c ∧ -x j + 3*((i : ℤ)+1) ≤ c := by
  induction hx with
  | constant => exact (change rfl).elim
  | up k hp ih =>
    simp only
    by_cases e : k = i+1
    · have := bounds hp j
      split_ifs <;> omega
    · simp only at change
      split_ifs at change ⊢ <;> omega
  | down k _ hp ih =>
    simp only
    by_cases e : k = i+1
    · have := bounds hp j
      split_ifs <;> omega
    · simp only at change
      split_ifs at change ⊢ <;> omega

private theorem stops_after (d : Bool) (n : ℕ) :
    stops (feasible d n) (width d n) := by
  rintro x ⟨c, hc, hx⟩ t i hi
  induction i with
  | zero =>
    have w : width d n t = 0 := by omega
    rw [if_pos w]
    have h := bounds hx 0
    cases d <;> simp [width] at w h <;> split_ifs at w <;> omega
  | succ i ih =>
    have step : x (i+1) ≤ t ↔ x i ≤ t := by
      by_cases e : x (i+1) = x i
      · rw [e]
      have hl := surcharge hx i i e
      have hr := surcharge hx i (i+1) e
      have pl := bounds hx i
      have pr := bounds hx (i+1)
      cases d <;> simp [width] at hi pl pr <;> split_ifs at hi <;> omega
    rw [step]
    by_cases early : i < width d n t
    · have he : width d n t = i+1 := by omega
      simp [he]
    exact ih (by omega)

private theorem examples (d : Bool) (n : ℕ) (t : ℤ)
    (ht : 0 < width d n t) (j : ℕ) (hj : j ≤ width d n t) :
    feasible d n (ladder (width d n) t j) := by
  have allow : d = true ∨ 0 ≤ t := by
    by_contra h
    simp [width, h] at ht
  have h : 3*(width d n t : ℤ) ≤ (n : ℤ) + 3 - (if 0 ≤ t then 5*(t+1) else -t) := by
    simp only [width, if_pos allow] at ht ⊢
    omega
  by_cases pos : 0 ≤ t
  · rw [if_pos pos] at h
    have b := Paid.constant (signed := d) t allow
    by_cases lt : j < width d n t
    · refine ⟨price t + 3*j + 5, ?_, ?_⟩
      · exact (show price t + 3*j + 5 ≤ (n : ℤ) by rw [price, if_pos pos]; omega)
      · convert Paid.up j b using 1
        funext k
        simp only [ladder, pos, lt, true_and, if_true]
        split <;> omega
    · refine ⟨price t, by rw [price, if_pos pos]; omega, ?_⟩
      convert b using 1
      funext k
      simp [ladder, lt, pos]
  · rw [if_neg pos] at h
    have yes := allow.resolve_right pos
    have b := Paid.constant (signed := d) (t+1) (Or.inl yes)
    by_cases lt : j < width d n t
    · refine ⟨price (t+1) + 3*j + 1, by unfold price; split <;> omega, ?_⟩
      convert Paid.down j yes b using 1
      funext k
      simp only [ladder, pos, lt, true_and, if_false]
      split <;> omega
    · refine ⟨price (t+1), by unfold price; split <;> omega, ?_⟩
      convert b using 1
      funext k
      simp [ladder, lt, pos]

/-- One explicit list suffices, and embeds in every successful list. -/
theorem optimal (d : Bool) (n : ℕ) :
    separates (feasible d n) (test (width d n) n) ∧
    ∀ {Q : Type} (v : Q → Row), separates (feasible d n) v →
      ∃ f : Questions (width d n) → Q, Function.Injective f := by
  refine ⟨fixed_upper n ?_ (stops_after d n), fun v => fixed_lower (examples d n) v⟩
  rintro x ⟨c,hc,hx⟩ i
  have := bounds hx i
  omega

end Budget24
