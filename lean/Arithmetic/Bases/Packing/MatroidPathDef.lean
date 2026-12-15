import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Abstract input and output of the finite augmenting-path argument. -/

namespace Rota
open Finset

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- The colour-column pairs represented by a placement. -/
def score (c b : α → ι) : ℕ := (univ.image fun x ↦ (c x, b x)).card

/-- Whenever more positions of colour i than of shortened column j have
been marked, a marked position of colour i can reach j or finish there. -/
def EdgeCover (c b : α → ι) (f : α) (Step : α → α → Prop) (End : α → Prop) : Prop :=
  ∀ (R : Finset α) (i j : ι), f ∈ R →
    (R.filter (fun y ↦ y ≠ f ∧ b y = j)).card < (R.filter (fun x ↦ c x = i)).card →
    ∃ x ∈ R, c x = i ∧ ((j = b f ∧ End x) ∨ ∃ y ∉ R, y ≠ f ∧ b y = j ∧ Step x y)

/-- σ sends a label to its new position. The depth d certifies the
triangular pattern of circuit incidences in each shortened column. -/
structure Improvement (c b : α → ι) (f : α) (Step : α → α → Prop) (End : α → Prop)
    (σ : Equiv.Perm α) (d : α → ℕ) : Prop where
  root : σ f ≠ f
  absent : ∀ x, σ x ≠ x → ∀ y, y ≠ f → b y = b (σ x) → c y ≠ c x
  distinct : ∀ x y, σ x ≠ x → σ y ≠ y → b (σ x) = b (σ y) → c x = c y → x = y
  terminal : ∀ x, σ x ≠ x → σ x = f → End x
  step : ∀ x, σ x ≠ x → σ x ≠ f → Step x (σ x)
  triangular : ∀ x y, σ x ≠ x → σ y ≠ y → σ x ≠ f → σ y ≠ f →
    b (σ x) = b (σ y) → Step x (σ y) → d (σ y) < d (σ x) ∨ y = x
  gain : score c b < score c (b ∘ σ)

/-- The finite exchange assertion, with no hypothesis about matroids. -/
def PathAssertion (α ι : Type*) [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] : Prop :=
  ∀ (r : ℕ) (c b : α → ι) (f : α) (Step : α → α → Prop) (End : α → Prop),
    4 * r ≤ Fintype.card ι + 3 →
    (∀ i, (univ.filter (fun x ↦ c x = i)).card ≤ r) →
    (∀ j, (univ.filter (fun x ↦ b x = j)).card ≤ r) →
    (∃ y, y ≠ f ∧ b y = b f ∧ c y = c f) →
    EdgeCover c b f Step End →
    ∃ (σ : Equiv.Perm α) (d : α → ℕ), Improvement c b f Step End σ d

end Rota
