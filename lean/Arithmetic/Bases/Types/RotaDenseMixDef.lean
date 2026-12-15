import Arithmetic.Bases.Types.RotaDenseTemplateDef
import Mathlib.Data.Real.Basic

/-! # A weighted family of balanced templates -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

variable {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The templates, with a small number of their occurrences rounded in each direction. -/
structure Mix (R : Binary.Rank α) (c : α → κ) (a : κ → ℕ) (n k s h : ℕ) where
  M : Fin h → Finset α
  w : Fin h → ℝ
  N : Fin h → ℕ
  f : Fin h → α → ℕ
  base : ∀ i, Repeat.Basis R n (M i)
  mass : ∑ i, w i = (s : ℝ)
  exact_w : ∀ x, ∑ i, (if x ∈ M i then w i else 0) = (a (c x) : ℝ)
  exact_f : ∀ x, ∑ i, (if x ∈ M i then f i x else 0) = a (c x)
  close : ∀ i x, x ∈ M i → |(f i x : ℝ) - w i| ≤ 1
  count : ∑ i, N i = n
  many : ∀ i, n ≤ 3*k*h*N i
  lo : ∀ i x, x ∈ M i → N i ≤ 2*k*f i x
  hi : ∀ i x, x ∈ M i → 2*k*f i x + N i ≤ 2*k*N i
  ample : ∀ i u, 2*k^2*a u + n ≤ 2*k^2*((M i).filter (fun x ↦ c x = u)).card
  near : ∀ i u, k^17 * Nat.dist (∑ x ∈ (M i).filter (fun x ↦ c x = u), f i x)
      (N i * a u) ≤ n * N i

def MixAssertion (α κ : Type*) [DecidableEq α] [Fintype α] [Fintype κ]
    [DecidableEq κ] : Prop :=
  ∀ (R : Binary.Rank α) (c : α → κ) (a : κ → ℕ) (n k s : ℕ),
    100 ≤ k → 0 < Fintype.card κ → Fintype.card κ ≤ k →
    (k*(k*(k^20)^(Fintype.card κ)))^100 ≤ n →
    ∑ u, a u = s → s ≤ n → n ≤ k*(n-s) → (∀ u, n ≤ k*a u) →
    Repeat.Bound R n →
    (∀ u, Repeat.Basis R n (univ.filter (fun x ↦ c x = u))) →
    ∃ h, 0 < h ∧ h ≤ k*(k^20)^(Fintype.card κ) ∧ Nonempty (Mix R c a n k s h)

end Rota.Dense
