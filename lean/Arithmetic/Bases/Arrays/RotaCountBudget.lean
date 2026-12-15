import Arithmetic.Bases.LabelledGirth.RotaGirthRank
import Arithmetic.Bases.LabelledGirth.RotaGirthCountJensen
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Counting flats by incidences

At a flat of relative corank `l`, averaging incidences over the available labels
costs a factor `l / (l - u)` when `u < l`. The product of these factors is a
binomial coefficient. At smaller coranks we simply count all one-point extensions.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Girth.Count

variable {α : Type*} [Fintype α]
variable {M : Matroid α} {F G Z Q : Set α} {n d p s₀ s N u : ℕ}

/-- The budget remaining at a flat of relative corank `l`. -/
def budget (N u l : ℕ) : ℕ :=
  (N + 1) ^ min l u * l.choose (min l u)

theorem budget_small {l : ℕ} (h : l ≤ u) :
    budget N u l = (N + 1) ^ l := by
  simp [budget, min_eq_left h]

theorem budget_step {l : ℕ} (h : u < l + 1) :
    (l + 1 - u) * budget N u (l + 1) = (l + 1) * budget N u l := by
  have hu : u ≤ l := Nat.le_of_lt_succ h
  rw [budget, budget, min_eq_right h.le, min_eq_right hu]
  calc
    _ = (N + 1) ^ u * ((l + 1).choose u * (l + 1 - u)) := by ring
    _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring

theorem budget_le {l : ℕ} (h : l ≤ N + 1) :
    budget N u l ≤ (N + 1) ^ (2 * u) := by
  have hu : min l u ≤ u := min_le_right _ _
  have hp := Nat.pow_le_pow_right (Nat.succ_pos N) hu
  have hc := (Nat.choose_le_pow l (min l u)).trans ((Nat.pow_le_pow_left h _).trans hp)
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul hp hc

theorem ceiling_bound (hp : 0 < p) (s : ℕ) :
    s ≤ p * ((s + p - 1) / p) := by
  have := Nat.div_add_mod (s + p - 1) p
  have := Nat.mod_lt (s + p - 1) hp
  omega

/-- Incidence counting with a lower bound per member and an upper bound per label. -/
theorem incidence_bound (L : Finset (Set α)) (U : Set α) (b c : ℕ)
    (hl : ∀ H ∈ L, b ≤ (U ∩ H).ncard)
    (hu : ∀ z ∈ U, degree L z ≤ c) :
    b * L.card ≤ U.ncard * c := by
  calc
    _ = ∑ _H ∈ L, b := by simp [Nat.mul_comm]
    _ ≤ ∑ H ∈ L, (U ∩ H).ncard := sum_le_sum hl
    _ = ∑ z ∈ U.toFinset, degree L z := (sum_degree L U).symm
    _ ≤ ∑ _z ∈ U.toFinset, c := sum_le_sum fun z hz ↦ hu z (Set.mem_toFinset.mp hz)
    _ = _ := by simp [Set.ncard_eq_toFinset_card']

/-- Integer form of the averaging step, with no division by the number of labels. -/
theorem average_step {q l m b : ℕ} (hp : 0 < p) (hs : s ≤ p * u)
    (hlu : u < l) (hq : p * l ≤ q) (hm : (q - s) * m ≤ q * b) :
    (l - u) * m ≤ l * b := by
  have hq0 : 0 < q := (Nat.mul_pos hp ((Nat.zero_le _).trans_lt hlu)).trans_le hq
  have hsum : l * s ≤ q * u := calc
    _ ≤ l * (p * u) := Nat.mul_le_mul_left _ hs
    _ = p * l * u := by ring
    _ ≤ q * u := Nat.mul_le_mul_right _ hq
  have hprod : q * (l - u) ≤ l * (q - s) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm q l]
    exact Nat.sub_le_sub_left hsum _
  apply Nat.le_of_mul_le_mul_left _ hq0
  calc
    _ = q * (l - u) * m := by ring
    _ ≤ l * (q - s) * m := Nat.mul_le_mul_right _ hprod
    _ = l * ((q - s) * m) := by ring
    _ ≤ l * (q * b) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end Rota.Girth.Count
