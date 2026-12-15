import Arithmetic.Bases.LabelledGirth.RotaGirthRank

/-! Interface for the local flat bounds in the deterministic power theorem. -/
noncomputable section
namespace Rota.Girth

/-- The fixed-row flat K and an auxiliary flat G controlling the movable
exterior labels in any specified flat F. -/
def PowerLocal (α ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ (n d : ℕ) (M : Matroid α) (c : α → ι) (A : ι → ι → α) (P : ι → ι → Prop),
    0 < d → 100000 * d ≤ n →
    Fintype.card ι = n → Fintype.card α = n ^ 2 →
    M.E = Set.univ → rk M Set.univ = n → HighGirth M n d →
    Layout c A → (∀ j, {i | P i j}.ncard ≤ d) → ¬ Solved M c →
    ∃ (j : ι) (H K : Set α) (u : ℕ),
      Closed M H ∧ rk M H < n ∧
      Closed M K ∧ K ⊆ H ∧ rk M K + u < n ∧
      (Set.univ \ K).ncard ≤ 14 * d * n ∧
      (∀ i, P i j → A i j ∈ K) ∧
      ∀ F : Set α, Closed M F →
        ∃ (G : Set α) (w : ℕ),
          Closed M G ∧ (Set.univ \ G).ncard ≤ 49 * d * n ∧
          rk M (F ∩ G) + w ≤ rk M F ∧
          ((movable A P j ∩ F) \ H).ncard ≤ (u + w) * n

end Rota.Girth
