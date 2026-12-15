import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith

/-!
# The four-weight obstruction

The largest weight in Example `hiddenpower` cannot start a chain or have
a predecessor, for any pairing with the four thresholds. We work over
the integers to keep subtraction exact. Only the lower bound on p is
needed, so the argument includes p = 2.
-/

namespace HiddenPower

def top (p : ℤ) : ℤ := 3 * p ^ 2 + 4 * p - 2

def weights (p : ℤ) : Finset ℤ := {3, 3 * p, 3 * p + 2, top p}

def thresholds (p : ℤ) : Finset ℤ := {3, 4, 3 * p + 1, 3 * p + 2}

/-- The correction at p = 2 matters for the third predecessor. -/
theorem predecessor_bound {p : ℤ} (hp : 2 ≤ p) :
    max (3 * p - 3) (max (3 * p ^ 2 - 4) (3 * p ^ 2 - p - 1)) ≤ 3 * p ^ 2 - 3 ∧
      3 * p ^ 2 - 3 < 3 * p ^ 2 + p - 4 := by
  rw [max_le_iff, max_le_iff]
  exact ⟨⟨by nlinarith, by omega, by omega⟩, by omega⟩

/-- A necessary condition for a decomposition into chains after an
arbitrary assignment of thresholds to the distinct weights. -/
def ChainCondition (p : ℤ) (τ : ℤ → ℤ) : Prop :=
  Set.InjOn τ ↑(weights p) ∧
  (∀ d ∈ weights p, τ d ∈ thresholds p ∧ τ d ≤ d) ∧
  ∀ d ∈ weights p, d = τ d ∨
    ∃ v ∈ weights p, v ≠ d ∧ τ v ≤ τ d ∧ d - τ d ≤ p * v - τ v

theorem no_chain {p : ℤ} (hp : 2 ≤ p) (τ : ℤ → ℤ) : ¬ ChainCondition p τ := by
  rintro ⟨hinj, ha, hc⟩
  have h₁ : 3 ∈ weights p := by simp [weights]
  have h₂ : 3 * p ∈ weights p := by simp [weights]
  have h₃ : 3 * p + 2 ∈ weights p := by simp [weights]
  have h₄ : top p ∈ weights p := by simp [weights]
  have h12 : τ 3 ≠ τ (3 * p) := fun e => (by omega : (3 : ℤ) ≠ 3 * p) (hinj h₁ h₂ e)
  have h13 : τ 3 ≠ τ (3 * p + 2) :=
    fun e => (by omega : (3 : ℤ) ≠ 3 * p + 2) (hinj h₁ h₃ e)
  have h23 : τ (3 * p) ≠ τ (3 * p + 2) :=
    fun e => (by omega : 3 * p ≠ 3 * p + 2) (hinj h₂ h₃ e)
  have a := ha _ h₁
  have b := ha _ h₂
  have c := ha _ h₃
  have d := ha _ h₄
  simp only [thresholds, Finset.mem_insert, Finset.mem_singleton] at a b c d
  have t₁ : τ 3 = 3 := by omega
  have t₂ : τ (3 * p) = 4 := by omega
  have t₃ : 3 * p + 1 ≤ τ (3 * p + 2) := by omega
  have t₄ : τ (top p) ≤ 3 * p + 2 := by omega
  have lo : 3 * p ^ 2 + p - 4 ≤ top p - τ (top p) := by
    unfold top at *
    linarith only [t₄]
  obtain ⟨ub, lt⟩ := predecessor_bound hp
  rw [max_le_iff, max_le_iff] at ub
  rcases hc _ h₄ with he | ⟨v, hv, hne, _, hstep⟩
  · have : 0 ≤ 3 * p ^ 2 - 3 := by nlinarith
    omega
  · have upper : p * v - τ v ≤ 3 * p ^ 2 - 3 := by
      simp only [weights, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | hv
      · linarith only [ub.1, t₁]
      · linarith only [ub.2.1, t₂]
      · linarith only [ub.2.2, t₃]
      · exact (hne hv).elim
    exact lt.not_ge (lo.trans (hstep.trans upper))


end HiddenPower
