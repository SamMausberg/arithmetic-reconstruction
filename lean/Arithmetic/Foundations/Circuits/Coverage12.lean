import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A finite version of the incidence bound for inputs and negations.
All inequalities are over natural numbers, with denominators cleared. -/
namespace Coverage

open Finset

variable {I G : Type*} (inputs : Finset I) (gates : Finset G)
  (sees : I → G → Prop) [∀ i g, Decidable (sees i g)]

/-- The choices of s gates missing an input are the subsets of its non-neighbours. -/
theorem missing_choices (i : I) (s : ℕ) :
    ((gates.powersetCard s).filter (fun S => ∀ g ∈ S, ¬ sees i g)).card =
      (gates.card - (gates.filter (sees i)).card).choose s := by
  classical
  have h : (gates.powersetCard s).filter (fun S => ∀ g ∈ S, ¬ sees i g) =
      (gates.filter (fun g => ¬ sees i g)).powersetCard s := by
    ext S
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨sub, size⟩, missing⟩
      exact ⟨fun g hg => mem_filter.mpr ⟨sub hg, missing g hg⟩, size⟩
    · rintro ⟨sub, size⟩
      exact ⟨⟨fun _ hg => (mem_filter.mp (sub hg)).1, size⟩,
        fun _ hg => (mem_filter.mp (sub hg)).2⟩
  rw [h, card_powersetCard]
  have p := filter_card_add_filter_neg_card_eq_card (s := gates) (sees i)
  congr 1
  omega

/-- Count pairs consisting of an input and an s-set missing it. -/
theorem incidence_sum (s : ℕ) :
    (∑ i ∈ inputs, (gates.card - (gates.filter (sees i)).card).choose s) =
      ∑ S ∈ gates.powersetCard s,
        (inputs.filter (fun i => ∀ g ∈ S, ¬ sees i g)).card := by
  classical
  simp_rw [← missing_choices gates sees]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun i (S : Finset G) => ∀ g ∈ S, ¬ sees i g)

/-- If every s-set of gates misses at most M inputs, bound how many
inputs are seen by at most d gates. -/
theorem low_degree {s d M : ℕ}
    (hmiss : ∀ S ∈ gates.powersetCard s,
      (inputs.filter (fun i => ∀ g ∈ S, ¬ sees i g)).card ≤ M) :
    (inputs.filter (fun i => (gates.filter (sees i)).card ≤ d)).card *
      (gates.card - d).choose s ≤ M * gates.card.choose s := by
  classical
  let B := inputs.filter (fun i => (gates.filter (sees i)).card ≤ d)
  let miss := fun i (S : Finset G) => ∀ g ∈ S, ¬ sees i g
  rw [Nat.mul_comm M, ← card_powersetCard]
  apply card_mul_le_card_mul miss (s := B)
  · intro i hi
    change _ ≤ ((gates.powersetCard s).filter (fun S => ∀ g ∈ S, ¬ sees i g)).card
    rw [missing_choices gates sees]
    exact Nat.choose_le_choose s (Nat.sub_le_sub_left (mem_filter.mp hi).2 gates.card)
  · intro S hS
    refine le_trans (card_le_card ?_) (hmiss S hS)
    intro i hi
    obtain ⟨hiB, he⟩ := (mem_bipartiteBelow miss).mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hiB).1, he⟩

/-- Multiply the one-draw estimates for drawing without replacement. -/
theorem choose_ratio {q r s a b : ℕ}
    (h : ∀ j < s, a * (q-j) ≤ b * (r-j)) :
    a^s * q.choose s ≤ b^s * r.choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have step := h s (Nat.lt_succ_self s)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc (b ^ _),
      Nat.choose_succ_right_eq, pow_succ, pow_succ]
    calc
      _ = (a ^ s * q.choose s) * (a * (q-s)) := by ac_rfl
      _ ≤ (b ^ s * r.choose s) * (b * (r-s)) := Nat.mul_le_mul prev step
      _ = _ := by ac_rfl

/-- A lower bound a/b for each conditional escape probability gives
B * a^s ≤ M * b^s, where B counts low-degree inputs. -/
theorem escape_bound {s d M a b : ℕ} (hs : s ≤ gates.card)
    (hmiss : ∀ S ∈ gates.powersetCard s,
      (inputs.filter (fun i => ∀ g ∈ S, ¬ sees i g)).card ≤ M)
    (hstep : ∀ j < s, a * (gates.card-j) ≤ b * (gates.card-d-j)) :
    (inputs.filter (fun i => (gates.filter (sees i)).card ≤ d)).card *
      a^s ≤ M * b^s := by
  let B := (inputs.filter (fun i => (gates.filter (sees i)).card ≤ d)).card
  have h := low_degree inputs gates sees (d := d) hmiss
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hs)
  calc
    _ = B * (a^s * gates.card.choose s) := by rw [← Nat.mul_assoc]
    _ ≤ B * (b^s * (gates.card-d).choose s) :=
      Nat.mul_le_mul_left B (choose_ratio hstep)
    _ = (B * (gates.card-d).choose s) * b^s := by ac_rfl
    _ ≤ (M * gates.card.choose s) * b^s := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

/-- In particular, every draw has at least q-d-(s-1) safe choices out of at
most q available gates, with truncation at zero when necessary. -/
theorem escape_count {s d M : ℕ} (hs : s ≤ gates.card)
    (hmiss : ∀ S ∈ gates.powersetCard s,
      (inputs.filter (fun i => ∀ g ∈ S, ¬ sees i g)).card ≤ M) :
    (inputs.filter (fun i => (gates.filter (sees i)).card ≤ d)).card *
      (gates.card - d - (s-1))^s ≤ M * gates.card^s := by
  apply escape_bound inputs gates sees hs hmiss
  intro j hj
  rw [Nat.mul_comm gates.card]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left (by omega) _) (Nat.sub_le _ _)


end Coverage
