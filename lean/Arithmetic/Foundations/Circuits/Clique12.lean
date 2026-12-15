import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The counting form of the two-sided restriction. The type V i is the
set of available vertices of colour i. In a clique of maximum size each
side chooses one vertex in each colour. A and B index the blocks. -/
namespace TwoSides
open scoped Classical

variable {C A B : Type} [LinearOrder C] [Nonempty C] (V : C → Type)
    (E : A → B → ∀ i j : C, V i → V j → Prop)

abbrev Left := ∀ i : C, A × V i
abbrev Right := ∀ i : C, B × V i

def MonoIndex {T : Type} (u : ∀ i : C, T × V i) : Prop :=
  ∀ i j : C, i ≠ j → (u i).1 = (u j).1

/-- Equal colours enforce the diagonal. Only entries strictly above it are queried. -/
def Compatible (u : Left (A := A) V) (v : Right (B := B) V) : Prop :=
  MonoIndex V u ∧ MonoIndex V v ∧ (∀ i, (u i).2 = (v i).2) ∧
  (∀ i j, i < j → E (u i).1 (v j).1 i j (u i).2 (v j).2)

def Clique (a : A) (b : B) (p : ∀ i, V i) : Prop :=
  ∀ i j, i < j → E a b i j (p i) (p j)

abbrev Host := {s : Left (A := A) V × Right (B := B) V // Compatible V E s.1 s.2}
abbrev Guest (a : A) (b : B) := {p : ∀ i, V i // Clique V E a b p}

omit [Nonempty C] in
theorem same {T : Type} {u : ∀ i, T × V i} (hu : MonoIndex V u) (i j : C) :
    (u i).1 = (u j).1 := by
  by_cases h : i = j
  · rw [h]
  exact hu _ _ h

/-- Once the indices have been chosen, completion of a coloured clique is unique. -/
def pack (c : C) : Host V E ≃ Σ a : A, Σ b : B, Guest V E a b where
  toFun r := ⟨(r.val.1 c).1, (r.val.2 c).1, fun i => (r.val.1 i).2, by
    intro i j hij
    change E _ _ i j (r.val.1 i).2 (r.val.1 j).2
    rw [same V r.property.1 c i, same V r.property.2.1 c j, r.property.2.2.1 j]
    exact r.property.2.2.2 i j hij⟩
  invFun r := ⟨(fun i => (r.1, r.2.2.val i), fun i => (r.2.1, r.2.2.val i)),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, r.2.2.property⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact Prod.ext (same V r.property.1 c i) rfl
    · funext i
      exact Prod.ext (same V r.property.2.1 c i) (r.property.2.2.1 i)
  right_inv r := by rfl

theorem restriction :
    Nonempty (Host V E) ↔ ∃ a b, Nonempty (Guest V E a b) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  constructor
  · rintro ⟨r⟩
    obtain ⟨a,b,p⟩ := pack V E c r
    exact ⟨a,b,⟨p⟩⟩
  · rintro ⟨a,b,⟨p⟩⟩
    exact ⟨(pack V E c).symm ⟨a,b,p⟩⟩

set_option synthInstance.maxSize 512 in
theorem numbers [Fintype C] [Fintype A] [Fintype B] [∀ i, Fintype (V i)] :
    Fintype.card (Host V E) = ∑ a : A, ∑ b : B, Fintype.card (Guest V E a b) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  rw [Fintype.card_congr (pack V E c), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Fintype.card_sigma


end TwoSides
