import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The four tests in a diamond

The three upper events have the same mass u. Every pair and the triple
have mass v. The fourth event J has mass t and contains each upper event
up to a null set. We compute the forced mass of J outside the three,
give finite probability models and determine when a fourth test rules
out a law that exists on every three tests.
-/

namespace FourTests
open Finset
noncomputable section

variable {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ}
variable {A B C J : Finset Ω} {u v t r q : ℝ}

def mass (w : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ i ∈ A, w i

structure Law [Fintype Ω] (w : Ω → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : mass w univ = 1

/-- Almost-sure implication, expressed only through intersection masses. -/
def Implies (w : Ω → ℝ) (A J : Finset Ω) : Prop := mass w (A ∩ J) = mass w A

structure Pair (w : Ω → ℝ) (A B : Finset Ω) (u v : ℝ) : Prop where
  first : mass w A = u
  second : mass w B = u
  both : mass w (A ∩ B) = v

structure Triple (w : Ω → ℝ) (A B C : Finset Ω) (u v : ℝ) : Prop extends Pair w A B u v where
  third : mass w C = u
  ac : mass w (A ∩ C) = v
  bc : mass w (B ∩ C) = v
  abc : mass w (A ∩ B ∩ C) = v

structure RootPair (w : Ω → ℝ) (J A B : Finset Ω) (t u v : ℝ) : Prop extends Pair w A B u v where
  root : mass w J = t
  left : Implies w A J
  right : Implies w B J

structure Diamond (w : Ω → ℝ) (J A B C : Finset Ω) (t u v : ℝ) : Prop
    extends Triple w A B C u v where
  root : mass w J = t
  left : Implies w A J
  middle : Implies w B J
  right : Implies w C J

omit [DecidableEq Ω] in
theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (A : Finset Ω) : 0 ≤ mass w A :=
  sum_nonneg fun i _ => hw i

omit [DecidableEq Ω] in
theorem mass_le_one [Fintype Ω] (hw : Law w) (A : Finset Ω) : mass w A ≤ 1 :=
  (sum_le_univ_sum_of_nonneg hw.nonneg).trans hw.total.le

theorem mass_union (w : Ω → ℝ) (A B : Finset Ω) :
    mass w (A ∪ B) = mass w A + mass w B - mass w (A ∩ B) :=
  eq_sub_of_add_eq sum_union_inter

theorem mass_diff (w : Ω → ℝ) (A B : Finset Ω) :
    mass w (A \ B) = mass w A - mass w (A ∩ B) := by
  rw [← sdiff_inter_self_left A B]
  exact sum_sdiff_eq_sub inter_subset_left

theorem Implies.iff_zero (hw : ∀ i, 0 ≤ w i) :
    Implies w A J ↔ ∀ i ∈ A, i ∉ J → w i = 0 := by
  have eq : Implies w A J ↔ mass w (A \ J) = 0 := by
    rw [mass_diff, sub_eq_zero, eq_comm]
    rfl
  rw [eq, mass, sum_eq_zero_iff_of_nonneg (fun i _ => hw i)]
  simp [mem_sdiff]

theorem Implies.union (ha : Implies w A J) (hb : Implies w B J) (hw : ∀ i, 0 ≤ w i) :
    Implies w (A ∪ B) J := by
  rw [Implies.iff_zero hw] at ha hb ⊢
  intro i hi
  exact (mem_union.mp hi).elim (ha i) (hb i)

theorem Implies.diff (h : Implies w A J) :
    mass w (J \ A) = mass w J - mass w A := by
  rw [mass_diff, inter_comm, h]

theorem Pair.bounds (h : Pair w A B u v) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ v ∧ v ≤ u := by
  rw [← h.both, ← h.first]
  exact ⟨mass_nonneg hw _, sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun i _ _ => hw i)⟩

theorem Pair.union_mass (h : Pair w A B u v) : mass w (A ∪ B) = 2 * u - v := by
  rw [mass_union, h.first, h.second, h.both, two_mul]

theorem Triple.union_mass (h : Triple w A B C u v) :
    mass w (A ∪ B ∪ C) = 3 * u - 2 * v := by
  have hh : (A ∪ B) ∩ C = A ∩ C ∪ B ∩ C := by
    ext i
    simp only [mem_inter, mem_union]
    tauto
  have he : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext i
    simp only [mem_inter]
    tauto
  rw [mass_union, h.toPair.union_mass, h.third, hh, mass_union, he, h.ac, h.bc, h.abc]
  ring

/-- The missing outcome in the three-test restriction containing J. -/
theorem RootPair.remaining (h : RootPair w J A B t u v) (hw : ∀ i, 0 ≤ w i) :
    mass w (J \ (A ∪ B)) = t - 2 * u + v := by
  rw [(h.left.union h.right hw).diff, h.root, h.toPair.union_mass]
  ring

/-- The forced mass inside J but outside all three upper events. -/
theorem Diamond.remaining (h : Diamond w J A B C t u v) (hw : ∀ i, 0 ≤ w i) :
    mass w (J \ (A ∪ B ∪ C)) = t - 3 * u + 2 * v := by
  rw [((h.left.union h.middle hw).union h.right hw).diff, h.root, h.toTriple.union_mass]
  ring

/-- Conditioning on J replaces u and v by t r and t r². -/
theorem conditional_obstruction (ht : 0 < t) (hr : 1 / 2 < r) (hr' : r < 1)
    (hw : ∀ i, 0 ≤ w i) : ¬ Diamond w J A B C t (t * r) (t * r ^ 2) := by
  intro h
  have hpos := mass_nonneg hw (J \ (A ∪ B ∪ C))
  rw [h.remaining hw] at hpos
  have hneg := mul_neg_of_pos_of_neg (mul_pos ht (sub_pos.mpr hr'))
    (show 1 - 2 * r < 0 by linarith)
  linarith only [hneg, hpos]

theorem four_obstruction (hq : 1 / 2 < q) (hq' : q < 1)
    (hw : ∀ i, 0 ≤ w i) : ¬ Diamond w J A B C q (q ^ 2) (q ^ 3) := by
  rw [sq q, show q ^ 3 = q * q ^ 2 by ring]
  exact conditional_obstruction (by linarith) hq hq' hw


/-- A realization on finitely many outcomes, indexed by their numbers. -/
def HasTriple (u v : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (A B C : Finset (Fin n)), Law w ∧ Triple w A B C u v

def HasRootPair (t u v : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (J A B : Finset (Fin n)), Law w ∧ RootPair w J A B t u v

def HasDiamond (t u v : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (J A B C : Finset (Fin n)), Law w ∧ Diamond w J A B C t u v

namespace Model

/-- Outcomes 0 and 1 represent the outside of J and J alone.
Outcomes 2 through 4 realize individual upper events. Outcome 5
realizes all three. Setting the mass at 4 to zero gives the model
for the two upper events with J. -/
def weights (outside inside single third common : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then outside else if i = 1 then inside else if i = 4 then third
  else if i = 5 then common else single

def root : Finset (Fin 6) := {1, 2, 3, 4, 5}
def left : Finset (Fin 6) := {2, 5}
def middle : Finset (Fin 6) := {3, 5}
def right : Finset (Fin 6) := {4, 5}

variable {o h a b c : ℝ}

theorem law (ho : 0 ≤ o) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : o + h + 2 * a + b + c = 1) : Law (weights o h a b c) := by
  constructor
  · intro i
    unfold weights
    split_ifs <;> assumption
  · rw [mass, show (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
    simp +decide [weights]
    linarith

theorem root_mass (o h a b c : ℝ) :
    mass (weights o h a b c) root = h + 2 * a + b + c := by
  simp +decide [mass, weights, root]
  ring

theorem pair (o h b u v : ℝ) :
    Pair (weights o h (u - v) b v) left middle u v := by
  constructor
  · simp +decide [mass, weights, left]
  · simp +decide [mass, weights, middle]
  · rw [show left ∩ middle = {5} by decide]
    simp +decide [mass, weights]

theorem triple (o h u v : ℝ) :
    Triple (weights o h (u - v) (u - v) v) left middle right u v := by
  refine ⟨pair _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp +decide [mass, weights, right]
  · rw [show left ∩ right = {5} by decide]
    simp +decide [mass, weights]
  · rw [show middle ∩ right = {5} by decide]
    simp +decide [mass, weights]
  · rw [show left ∩ middle ∩ right = {5} by decide]
    simp +decide [mass, weights]

theorem root_pair (t u v : ℝ) :
    RootPair (weights (1 - t) (t - 2 * u + v) (u - v) 0 v) root left middle t u v := by
  refine ⟨pair _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [root_mass]
    ring
  · rw [Implies, show left ∩ root = left by decide]
  · rw [Implies, show middle ∩ root = middle by decide]

theorem diamond (t u v : ℝ) :
    Diamond (weights (1 - t) (t - 3 * u + 2 * v) (u - v) (u - v) v)
      root left middle right t u v := by
  refine ⟨triple _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [root_mass]
    ring
  · rw [Implies, show left ∩ root = left by decide]
  · rw [Implies, show middle ∩ root = middle by decide]
  · rw [Implies, show right ∩ root = right by decide]

end Model

/-- Exact feasibility of the three upper events. -/
theorem triple_iff : HasTriple u v ↔ 0 ≤ v ∧ v ≤ u ∧ 3 * u - 2 * v ≤ 1 := by
  constructor
  · rintro ⟨_, _, A, B, C, hw, h⟩
    obtain ⟨hv, hle⟩ := h.toPair.bounds hw.nonneg
    exact ⟨hv, hle, h.union_mass ▸ mass_le_one hw (A ∪ B ∪ C)⟩
  · rintro ⟨hv, hle, hu⟩
    refine ⟨6, _, _, _, _, ?_, Model.triple 0 (1 - 3 * u + 2 * v) u v⟩
    exact Model.law le_rfl (by linarith) (sub_nonneg.mpr hle) (sub_nonneg.mpr hle) hv (by ring)

/-- Exact feasibility after deleting any one upper event. -/
theorem root_pair_iff :
    HasRootPair t u v ↔ 0 ≤ v ∧ v ≤ u ∧ 2 * u - v ≤ t ∧ t ≤ 1 := by
  constructor
  · rintro ⟨_, _, J, A, B, hw, h⟩
    obtain ⟨hv, hle⟩ := h.toPair.bounds hw.nonneg
    have hp := mass_nonneg hw.nonneg (J \ (A ∪ B))
    rw [h.remaining hw.nonneg] at hp
    exact ⟨hv, hle, by linarith, h.root ▸ mass_le_one hw J⟩
  · rintro ⟨hv, hle, hu, ht⟩
    refine ⟨6, _, _, _, _, ?_, Model.root_pair t u v⟩
    exact Model.law (sub_nonneg.mpr ht) (by linarith) (sub_nonneg.mpr hle) le_rfl hv (by ring)

/-- Exact feasibility of the four tests, including the endpoints. -/
theorem diamond_iff :
    HasDiamond t u v ↔ 0 ≤ v ∧ v ≤ u ∧ 3 * u - 2 * v ≤ t ∧ t ≤ 1 := by
  constructor
  · rintro ⟨_, _, J, A, B, C, hw, h⟩
    obtain ⟨hv, hle⟩ := h.toPair.bounds hw.nonneg
    have hp := mass_nonneg hw.nonneg (J \ (A ∪ B ∪ C))
    rw [h.remaining hw.nonneg] at hp
    exact ⟨hv, hle, by linarith, h.root ▸ mass_le_one hw J⟩
  · rintro ⟨hv, hle, hu, ht⟩
    refine ⟨6, _, _, _, _, _, ?_, Model.diamond t u v⟩
    exact Model.law (sub_nonneg.mpr ht) (by linarith) (sub_nonneg.mpr hle)
      (sub_nonneg.mpr hle) hv (by ring)


/-- The empty outcome of the upper triple is forced in any realization. -/
theorem upper_empty [Fintype Ω] (hw : Law w) (h : Triple w A B C (q ^ 2) (q ^ 3)) :
    mass w (univ \ (A ∪ B ∪ C)) = (1 - q) ^ 2 * (1 + 2 * q) := by
  rw [mass_diff, univ_inter, hw.total, h.union_mass]
  ring

/-- In the same triple, the outcome where only A occurs has mass q² − q³. -/
theorem upper_single (h : Triple w A B C (q ^ 2) (q ^ 3)) :
    mass w (A \ (B ∪ C)) = q ^ 2 - q ^ 3 := by
  have he : A ∩ B ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext i
    simp only [mem_inter]
    tauto
  rw [mass_diff, inter_union_distrib_left, mass_union, he, h.first, h.both, h.ac, h.abc]
  ring

/-- The proposed conditional moments alone are impossible. No assumption
on the events outside J or on the total mass of the ambient space is needed. -/
theorem conditional_triple_impossible (ht : 0 < mass w J)
    (hr : 1 / 2 < r) (hr' : r < 1) (hw : ∀ i, 0 ≤ w i) :
    ¬ Triple w (A ∩ J) (B ∩ J) (C ∩ J) (mass w J * r) (mass w J * r ^ 2) := by
  intro h
  apply conditional_obstruction (A := A ∩ J) (B := B ∩ J) (C := C ∩ J)
    (J := J) ht hr hr' hw
  refine ⟨h, rfl, ?_, ?_, ?_⟩ <;> simp [Implies, inter_assoc]

/-- The residual mass controls the entire conditional problem. -/
theorem residual (t r : ℝ) :
    t - 3 * (t * r) + 2 * (t * r ^ 2) = t * (1 - r) * (1 - 2 * r) := by ring

theorem residual_negative (ht : 0 < t) (hr : 1 / 2 < r) (hr' : r < 1) :
    t - 3 * (t * r) + 2 * (t * r ^ 2) < 0 := by
  rw [residual]
  exact mul_neg_of_pos_of_neg (mul_pos ht (sub_pos.mpr hr')) (by linarith)

/-- Exact conditional threshold, allowing also the deterministic endpoint. -/
theorem conditional_iff (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    HasDiamond t (t * r) (t * r ^ 2) ↔ r ≤ 1 / 2 ∨ r = 1 := by
  rw [diamond_iff]
  constructor
  · rintro ⟨_, _, h, _⟩
    rcases hr'.eq_or_lt with h1 | h1
    · exact Or.inr h1
    left
    by_contra! hgt
    linarith only [h, residual_negative ht hgt h1]
  · intro h
    have hle : r ^ 2 ≤ r := by
      rw [sq]
      exact mul_le_of_le_one_right hr hr'
    refine ⟨mul_nonneg ht.le (sq_nonneg _), mul_le_mul_of_nonneg_left hle ht.le, ?_, ht'⟩
    have hnonneg : 0 ≤ t - 3 * (t * r) + 2 * (t * r ^ 2) := by
      rw [residual]
      rcases h with h | rfl
      · exact mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hr')) (by linarith)
      · simp
    linarith

/-- A concrete probability array for the three upper events alone.
The unused outcome of the general six-outcome construction has mass zero. -/
theorem upper_model (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let w := Model.weights 0 ((1 - q) ^ 2 * (1 + 2 * q))
      (q ^ 2 - q ^ 3) (q ^ 2 - q ^ 3) (q ^ 3)
    Law w ∧ Triple w Model.left Model.middle Model.right (q ^ 2) (q ^ 3) := by
  have hle : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq hq' (by decide)
  exact ⟨Model.law le_rfl (by positivity) (sub_nonneg.mpr hle)
    (sub_nonneg.mpr hle) (by positivity) (by ring), Model.triple _ _ _ _⟩

/-- All three-test restrictions work throughout the unit interval.
By symmetry, deleting an upper event gives the same two-event data
inside J for each of the three choices. -/
theorem proper_triples (hq : 0 ≤ q) (hq' : q ≤ 1) :
    HasTriple (q ^ 2) (q ^ 3) ∧ HasRootPair q (q ^ 2) (q ^ 3) := by
  constructor
  · exact ⟨6, _, _, _, _, upper_model hq hq'⟩
  · rw [root_pair_iff]
    refine ⟨by positivity, pow_le_pow_of_le_one hq hq' (by decide), ?_, hq'⟩
    linarith only [mul_nonneg hq (sq_nonneg (1 - q))]

/-- The fourth test fails strictly between one half and one, and exactly
there. A joint law exists at the endpoints. -/
theorem sharp_four (hq : 0 ≤ q) (hq' : q ≤ 1) :
    HasDiamond q (q ^ 2) (q ^ 3) ↔ q ≤ 1 / 2 ∨ q = 1 := by
  rcases hq.eq_or_lt with rfl | hp
  · rw [diamond_iff]
    norm_num
  · rw [sq q, show q ^ 3 = q * q ^ 2 by ring]
    exact conditional_iff hp hq' hq hq'

/-- A minimal four-test obstruction. Either type of three-test restriction
has a finite probability law. No finite law realizes all four tests. -/
theorem minimal_four (hq : 1 / 2 < q) (hq' : q < 1) :
    HasTriple (q ^ 2) (q ^ 3) ∧ HasRootPair q (q ^ 2) (q ^ 3) ∧
      ¬ HasDiamond q (q ^ 2) (q ^ 3) := by
  have hp : 0 ≤ q := by linarith
  obtain ⟨h₁, h₂⟩ := proper_triples hp hq'.le
  refine ⟨h₁, h₂, ?_⟩
  rw [sharp_four hp hq'.le]
  exact not_or.mpr ⟨hq.not_ge, hq'.ne⟩


end
end FourTests
