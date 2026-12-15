import Mathlib.Data.Real.Sign
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Rooted trees and signed powers of differences

The negative eigenvalue obstruction in paper LP. Encode a rooted tree by
its root r and its parent map, with r its own parent. We can even allow
arbitrary parent maps fixing the root. Put mass zero on forbidden states.

For each i different from r the two moves replace the parent of i by r
or reroot at i after that replacement. For a fixed *target* root r these
come respectively from root r and root i, with exactly the same overwrite
on the pair of labels. This is the transpose viewpoint on the operator.
-/
namespace RootedTransfers23

open Finset

section Sparsity

noncomputable section
open scoped Classical

/-- The two signs in the two vertex blocks are opposite. Each unordered edge
is represented just once, by putting its smaller endpoint first. -/
def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e ↦ e.1 < e.2 ∧ G.Adj e.1 e.2

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (x : Fin n → Fin d → ℝ) : Matrix (edges G) (Fin n × Fin d) ℝ :=
  fun e j ↦
    let t := x e.val.1 j.2 - x e.val.2 j.2
    (if j.1 = e.val.1 then 1 else if j.1 = e.val.2 then -1 else 0) *
      (Real.sign t * |t| ^ (p - 1))

def sparse {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty →
    ((edges G).filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U).card ≤ d * (U.card - 1)

/-- Dewar, Kitson and Nixon, Conjecture 2.7, for each fixed p and d.
This is the full specification. The paper proves the stated ranges. -/
def sparsityConjecture : Prop :=
  ∀ p : ℝ, 1 < p → p ≠ 2 → ∀ d : ℕ, 0 < d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ x : Fin n → Fin d → ℝ, (rigidityMatrix G p x).rank = (edges G).card) ↔ sparse G d

end
end Sparsity

variable {V : Type} [DecidableEq V]

/-- No negative eigenvalue on the root choices left after fixing some pointers. -/
lemma root_choices (U : Finset V) (b : V → ℝ) {c : ℝ} (hc : 0 < c)
    (he : ∀ r ∈ U, c * b r + (∑ i ∈ U.erase r, (b r + b i)) = 0) :
    ∀ r ∈ U, b r = 0 := by
  intro r hr
  by_cases h : U.card = 1
  · have h' : U.erase r = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hr, h])
    have := he r hr
    rw [h', sum_empty, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc.ne'
  have hu : 2 ≤ U.card := by
    have := card_pos.mpr (show U.Nonempty from ⟨r, hr⟩)
    omega
  have hu' : (2 : ℝ) ≤ U.card := by exact_mod_cast hu
  have term (j) (hj : j ∈ U) :
      (c + U.card - 2) * b j + (∑ i ∈ U, b i) = 0 := by
    have eq := he j hj
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hj,
        Nat.cast_sub (by omega), Nat.cast_one, sum_erase_eq_sub hj] at eq
    linarith only [eq]
  have total := sum_eq_zero term
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at total
  have zero : (∑ i ∈ U, b i) = 0 := by
    apply (mul_eq_zero.mp (show (c + 2 * U.card - 2) * (∑ i ∈ U, b i) = 0 by
      linarith only [total])).resolve_left
    linarith
  have eq := term r hr
  rw [zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by linarith)

/-- Parents at both labels in a move ending at r. -/
def attach (r i : V) (p : V → V) : V → V :=
  fun j ↦ if j = r ∨ j = i then r else p j

/-- A test looks only at the parents of the labels in S. -/
def Reads (S : Finset V) (g : (V → V) → ℝ) : Prop :=
  ∀ p q, (∀ j ∈ S, p j = q j) → g p = g q

lemma forget_attachment {r i : V} {S : Finset V} {g : (V → V) → ℝ}
    (hg : Reads S g) : Reads (S.erase i) (g ∘ attach r i) := by
  intro p q hp
  apply hg
  intro j hj
  unfold attach
  split
  · rfl
  · rename_i h
    exact hp j (mem_erase.mpr ⟨fun h' ↦ h (Or.inr h'), hj⟩)

lemma unchanged {r i : V} {S : Finset V} {g : (V → V) → ℝ}
    (hg : Reads S g) (hr : r ∉ S) (hi : i ∉ S) :
    g ∘ attach r i = g := by
  funext p
  apply hg
  intro j hj
  exact if_neg (by rintro (rfl | rfl) <;> contradiction)

variable [Fintype V]

/-- Test functions are arbitrary, so this is the eigenvector relation on every
root fibre. The eigenvalue under consideration is minus c. -/
def TransferEquation (B : V → ((V → V) → ℝ) → ℝ) (c : ℝ) : Prop :=
  ∀ (r : V) (g : (V → V) → ℝ),
    c * B r g + (∑ i ∈ univ.erase r,
      (B r (g ∘ attach r i) + B i (g ∘ attach r i))) = 0

/-- The triangular step. An overwritten parent in S costs one fewer test,
so the remaining terms involve only choices of a root outside S. -/
theorem fibre_cancellation (B : V → ((V → V) → ℝ) → ℝ) {c : ℝ}
    (hc : 0 < c) (he : TransferEquation B c) (S : Finset V) :
    ∀ g, Reads S g → ∀ r ∉ S, B r g = 0 := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro g hg
    have step (r) (hr : r ∈ univ \ S) :
        c * B r g + (∑ i ∈ (univ \ S).erase r, (B r g + B i g)) = 0 := by
      have out := (mem_sdiff.mp hr).2
      rw [← show (univ.erase r).filter (fun i ↦ i ∉ S) = (univ \ S).erase r by
            ext i; simp, sum_filter]
      convert he r g using 2
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · have low := ih (S.erase i) (erase_ssubset hi)
          (g ∘ attach r i) (forget_attachment hg)
        rw [if_neg (by simpa using hi), low r (by simp [out]), low i (by simp), add_zero]
      · rw [if_pos hi, unchanged hg out hi]
    intro r hr
    exact root_choices (univ \ S) (fun i ↦ B i g) hc step r (by simp [hr])

noncomputable def testMass (b : V → (V → V) → ℝ) (r : V) (g : (V → V) → ℝ) :=
  ∑ p, b r p * g p

/-- A signed mass satisfying the negative eigenvalue equation vanishes,
also when supported on any smaller collection of rooted trees. -/
theorem no_negative_eigenvalue (b : V → (V → V) → ℝ) {c : ℝ} (hc : 0 < c)
    (root : ∀ r p, p r ≠ r → b r p = 0) (he : TransferEquation (testMass b) c) :
    ∀ r p, b r p = 0 := by
  classical
  intro r p
  by_cases hp : p r = r
  · let g (q : V → V) : ℝ := if ∀ j ≠ r, q j = p j then 1 else 0
    have hg : Reads (univ.erase r) g := by
      intro u v huv
      have h (j) (hjr : j ≠ r) : u j = v j := huv j (by simp [hjr])
      unfold g
      have eq : (∀ j ≠ r, u j = p j) ↔ (∀ j ≠ r, v j = p j) :=
        ⟨fun a j hj ↦ (h j hj).symm.trans (a j hj),
         fun a j hj ↦ (h j hj).trans (a j hj)⟩
      simp only [eq]
    have h := fibre_cancellation (testMass b) hc he _ g hg r (by simp)
    unfold testMass at h
    rw [sum_eq_single p] at h
    · simpa [g] using h
    · intro q _ hq
      by_cases hqr : q r = r
      · have diff : ¬ ∀ j ≠ r, q j = p j := by
          intro eq
          apply hq
          funext j
          by_cases hj : j = r
          · subst j; exact hqr.trans hp.symm
          · exact eq j hj
        rw [show g q = 0 from if_neg diff, mul_zero]
      · rw [root r q hqr, zero_mul]
    · simp
  · exact root r p hp

end RootedTransfers23
