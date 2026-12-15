import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
"How far can a greedy packing drift?", Section 5.
A prefix count has discrepancy strictly below one on every interval
if and only if it comes from a single rational offset of the same
denominator. The argument uses the maximum of a bounded set of
integer errors, so it also works with a non-reduced denominator.
-/
namespace Packing16

/-- The signed error in units of 1/q. Time 0 means the empty prefix. -/
def err (p q : ℤ) (A : ℕ → ℤ) (t : ℕ) : ℤ := q * A t - (t : ℤ) * p

def balanced (p q : ℤ) (A : ℕ → ℤ) : Prop :=
  ∀ s t : ℕ, err p q A s - err p q A t < q

theorem offset_iff (p q : ℤ) (hq : 0 < q) (A : ℕ → ℤ) (h0 : A 0 = 0) :
    balanced p q A ↔
      ∃ a : ℤ, 0 ≤ a ∧ a < q ∧ ∀ t : ℕ, A t = (t * p + a) / q := by
  have zero : err p q A 0 = 0 := by simp [err, h0]
  have equivalence (a : ℤ) (t : ℕ) :
      A t = (t * p + a) / q ↔ err p q A t ≤ a ∧ a - err p q A t < q := by
    rw [eq_comm, Int.ediv_eq_iff_of_pos hq]
    unfold err
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hb : BddAbove (Set.range (err p q A)) := by
      refine ⟨q, ?_⟩
      rintro _ ⟨t, rfl⟩
      have := h t 0
      omega
    obtain ⟨a, ha, hmax⟩ := Int.exists_greatest_of_bdd
      hb (Set.range_nonempty (err p q A))
    obtain ⟨s, rfl⟩ := ha
    have ha0 := hmax _ (Set.mem_range_self (f := err p q A) 0)
    have ha1 := h s 0
    refine ⟨_, by omega, by omega, fun t => (equivalence _ t).mpr ⟨?_, h s t⟩⟩
    exact hmax _ (Set.mem_range_self t)
  · rintro ⟨a, -, -, ha⟩ s t
    obtain ⟨hs, -⟩ := (equivalence a s).mp (ha s)
    obtain ⟨-, ht⟩ := (equivalence a t).mp (ha t)
    omega

/-- Shifting the origin of time by q preserves all interval counts. -/
theorem shift (p q : ℤ) (hq : 0 < q) (A : ℕ → ℤ) (h0 : A 0 = 0)
    (h : balanced p q A) (t : ℕ) : A (t + q.toNat) = A t + p := by
  obtain ⟨a, -, -, ha⟩ := (offset_iff p q hq A h0).mp h
  rw [ha, ha t, Nat.cast_add, Int.toNat_of_nonneg hq.le]
  rw [show ((t : ℤ) + q) * p + a = t * p + a + p * q by ring]
  exact Int.add_mul_ediv_right _ _ (ne_of_gt hq)

end Packing16
