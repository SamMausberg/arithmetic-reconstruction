import Arithmetic.Bases.LabelledGirth.RotaGirthReachBlock

/-!
# Sparse columns as boundary conditions
All columns in a small reservation set may be protected simultaneously.
-/
noncomputable section
namespace Rota.Girth.Pivot

structure SparseTools (α ι : Type*) [Fintype α] [Fintype ι] : Prop where
  repair_many : ∀ {n d : ℕ} {M : Matroid α} {P : ι → ι → Prop} {c : α → ι}
    {X : ι → ι → α} {j : ι} {S : Set ι},
    Large M P n d → Layout c X → S.ncard ≤ n/100 →
    ¬ M.IsBase (col X j) → Sparse n (M.closure (col X j)) →
    ∃ Y, Layout c Y ∧ fixes X P Y ∧ score M X < score M Y ∧
      ∀ k ∈ S, k ≠ j → ∀ i, Y i k = X i k
  flex_helper : ∀ {n d : ℕ} {M : Matroid α} {P : ι → ι → Prop} {c : α → ι}
    {X : ι → ι → α} {j k : ι} {S : Set ι},
    Large M P n d → Fintype.card α = n^2 → Layout c X → S.ncard ≤ n/100 →
    ¬ M.IsBase (col X j) → ¬ active M X j k → Sparse n (face M X j k) →
    ∃ i l, l ∉ S ∧ l ≠ j ∧ ¬ P i j ∧ ¬ P i l ∧ active M X j i ∧
      X i l ∉ face M X j k ∧ flex M X n l i

end Rota.Girth.Pivot
