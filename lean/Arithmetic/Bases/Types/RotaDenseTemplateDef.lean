import Arithmetic.Bases.Types.RotaRepeatRank
import Mathlib.Data.Nat.Dist

/-!
# Balanced templates for weighted basis rows

A template is a short family of bases balanced in its per-colour counts.
The incidence total of each individual point is exact.
-/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

variable {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]

structure Template (R : Binary.Rank α) (n : ℕ) (c : α → κ)
    (s : κ → ℕ) (S H : ℕ) (U : Fin H → Finset α) : Prop where
  base : ∀ i, Repeat.Basis R n (U i)
  quota : ∀ i u, Nat.dist (S * ((U i).filter (fun x ↦ c x = u)).card) (n * s u)
    ≤ S * Fintype.card κ
  freq : ∀ x, S * Repeat.freq U x = H * s (c x)

end Rota.Dense
