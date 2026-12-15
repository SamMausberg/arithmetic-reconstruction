import Arithmetic.Bases.Types.RotaDenseRank

/-! # The simultaneous projected prefix for repeated bases -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

def threshold (k t : ℕ) : ℕ := (k*(k*(k^20)^t))^100

lemma threshold_pos {k t : ℕ} (hk : 100 ≤ k) : 0 < threshold k t := by
  have h : 0 < k := by omega
  unfold threshold
  exact pow_pos (Nat.mul_pos h (Nat.mul_pos h (pow_pos (pow_pos h _) _))) _

def PrefixAssertion (α κ τ : Type*) [DecidableEq α] [Fintype α] [Fintype κ]
    [DecidableEq κ] [Fintype τ] : Prop :=
  ∀ (R : Binary.Rank α) (c : α → κ) (a : κ → ℕ) (n k s : ℕ) (P : τ → Projection R n),
    100 ≤ k → 0 < Fintype.card κ → Fintype.card κ ≤ k →
    threshold k (Fintype.card κ) ≤ n → Fintype.card τ ≤ 2^n →
    ∑ u, a u = s → s ≤ n → n ≤ k*(n-s) → (∀ u, n ≤ k*a u) →
    Repeat.Bound R n →
    (∀ u, Repeat.Basis R n (univ.filter (fun x ↦ c x = u))) →
    ∃ V : Fin n → Finset α,
      (∀ j u, ((V j).filter (fun x ↦ c x = u)).card = a u) ∧
      (∀ x, Repeat.freq V x = a (c x)) ∧
      ∀ z, s * (P z).q ≤ ∑ j, (P z).r (V j)

end Rota.Dense
