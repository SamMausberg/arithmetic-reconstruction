import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-!
# Agreement of designated entries in a finite fibre

The systematic coordinates determine the difference of two messages.
Only pairs of seeds need to be counted. The theorem assumes a uniform
upper bound on the fibres of each nonzero difference. It has no
computational hardness hypothesis.
-/
namespace Entries23

variable {S A B T : Type*} [AddCommGroup A] [AddCommGroup B]
variable (g : S → A) (h : S → B) (L : T → A →+ B)

def observed (t : T) (s : S) (b : A) : A × B :=
  (g s + b, h s + L t b)

theorem collision {t : T} {s w : S} {a b : A} (hab : a ≠ b)
    (e : observed g h L t s a = observed g h L t w b) :
    g w - g s ≠ 0 ∧ L t (g w - g s) = h w - h s := by
  have e₁ : g s + a = g w + b := congrArg Prod.fst e
  have e₂ : h s + L t a = h w + L t b := congrArg Prod.snd e
  have eq : g w - g s = a - b := calc
    _ = (g w + b) - g s - b := by abel
    _ = _ := by rw [← e₁]; abel
  rw [eq, map_sub]
  refine ⟨sub_ne_zero.mpr hab, ?_⟩
  calc
    L t a - L t b = h s + L t a - L t b - h s := by abel
    _ = h w - h s := by rw [e₂]; abel

open Finset
variable [Fintype S] [Fintype T] [DecidableEq T] [DecidableEq B]

/-- Outside a single exceptional set the conclusion holds simultaneously
for every observed value, including values with multiple seed preimages. -/
theorem common_entries (M : ℕ)
    (bound : ∀ d : A, d ≠ 0 → ∀ y : B,
      #{t : T | L t d = y} ≤ M) :
    ∃ bad : Finset T, bad.card ≤ Fintype.card S * Fintype.card S * M ∧
      ∀ t ∉ bad, ∀ s w : S, ∀ a b : A,
        observed g h L t s a = observed g h L t w b → a = b := by
  classical
  let E := fun p : S × S =>
    if g p.2 - g p.1 = 0 then (∅ : Finset T)
    else univ.filter (fun t : T => L t (g p.2 - g p.1) = h p.2 - h p.1)
  refine ⟨univ.biUnion E, ?_, ?_⟩
  · apply card_biUnion_le.trans
    calc
      ∑ p : S × S, (E p).card ≤ ∑ _ : S × S, M := by
        apply sum_le_sum
        intro p _
        unfold E
        split
        · simp
        · exact bound _ (by assumption) _
      _ = _ := by simp [Fintype.card_prod]
  · intro t outside s w a b e
    by_contra hne
    obtain ⟨nz, he⟩ := collision g h L hne e
    apply outside
    apply mem_biUnion.mpr
    refine ⟨(s,w), mem_univ _, ?_⟩
    simp only [E, if_neg nz, mem_filter, mem_univ, true_and]
    exact he

/-- Fix the public input and the coins of an observer. The questions may
depend on previous replies. Pad each transcript to q bits. A list of at
most k guesses per transcript covers at most 2^q * k possible words. -/
theorem adaptive_lists {X : Type*} [Fintype X] [DecidableEq X] (q k : ℕ)
    (reply : X → Fin q → Bool) (guesses : (Fin q → Bool) → Finset X)
    (small : ∀ t, (guesses t).card ≤ k) :
    #{x : X | x ∈ guesses (reply x)} ≤ 2^q * k := by
  calc
    _ ≤ (univ.biUnion guesses).card := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨reply x, mem_univ _, (mem_filter.mp hx).2⟩
    _ ≤ ∑ t, (guesses t).card := card_biUnion_le
    _ ≤ ∑ _ : Fin q → Bool, k := sum_le_sum (fun t _ => small t)
    _ = _ := by simp

end Entries23
