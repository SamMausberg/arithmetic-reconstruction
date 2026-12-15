import Arithmetic.Bases.Packing.MatroidPaths
import Arithmetic.Bases.Arrays.RotaExchange
import Mathlib.Data.Fintype.Sigma

/-!
# A linear width theorem for rainbow bases in arbitrary matroids
-/
namespace Rota

open Matroid

/-- A rank-r matroid whose ground set is partitioned into m labelled
bases has a rainbow rearrangement whenever m + 3 ≥ 4 r. -/
theorem width_labelled {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (r : ℕ) (hr : M.eRank = r) (hw : 4 * r ≤ Fintype.card ι + 3) :
    RainbowPacking M c := by
  classical
  exact packing_of_paths (pathAssertion α ι) hc r hr hw

/-- Given a family of m bases, send each occurrence to one of m outputs.
Each output is a basis, with all source indices distinct. The ambient
matroid is arbitrary and repetitions across the input bases are allowed. -/
theorem width {β ι : Type*} [Fintype ι] (M : Matroid β)
    (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (r : ℕ) (hr : M.eRank = r) (hw : 4 * r ≤ Fintype.card ι + 3) :
    Rearrangement M B := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨Sigma.fst, isEmptyElim, isEmptyElim, isEmptyElim⟩
  | inr he =>
    letI : ∀ i, Fintype (B i) := fun i ↦
      (Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hr)).fintype
    exact descend_rows hB (width_labelled _ _ (lift_rows hB) r ((lift_rank hB).trans hr) hw)

end Rota
