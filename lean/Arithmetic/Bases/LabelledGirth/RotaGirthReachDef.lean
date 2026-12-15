import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef

/-!
# Witnesses for propagation from a deficient column

At each time, each marked row in a column has a proper flat witnessing its
removal. The height orders the witnesses. Each flat can miss original entries
from earlier removals, but must contain all the other original entries apart
from the one currently removed.
-/
noncomputable section
namespace Rota.Girth
variable {α ι : Type*}

/-- The exceptional columns depend on the witness. -/
def ReachCover (X : ι → ι → α) (P : ι → ι → Prop) (W : ι → Set ι)
    (T : ℕ) (j : ι) (H : Set α) : Prop :=
  ∃ E : Set ι, E.ncard ≤ 2^(T+3) ∧
    ∀ i l, X i l ∉ H → ¬ P i l → ¬ P i j → l ∈ E ∨ i ∈ W j ∨ i ∈ W l

structure ReachData (n d T : ℕ) (M : Matroid α) (c : α → ι)
    (A : ι → ι → α) (P : ι → ι → Prop) where
  X : ι → ι → α
  layout : Layout c X
  fixed : ∀ i j, P i j → X i j = A i j
  root : ι
  W : ℕ → ι → Set ι
  height : ℕ → ι → ι → ℕ
  bound : ∀ t, t ≤ T → ∀ j, (W t j).ncard ≤ 9*d
  start : ∀ t, t < T → ∃ H : Set α, Closed M H ∧ rk M H < n ∧
    (∀ i, X i root ∈ H) ∧ ReachCover X P (W (t+1)) T root H
  step : ∀ t, t < T → ∀ j k, k ∈ W t j → ∃ H : Set α,
    Closed M H ∧ X k j ∉ H ∧
    (∀ i, P i j → X i j ∈ H) ∧
    (∀ i, i ≠ k → X i j ∉ H → i ∈ W t j ∧ height t j i < height t j k) ∧
    ReachCover X P (W (t+1)) T j H

def ReachLocal (α ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ (n d T : ℕ) (M : Matroid α) (c : α → ι) (A : ι → ι → α) (P : ι → ι → Prop),
    0 < d → 1 ≤ T → 100000*d ≤ n →
    1000*(T+1)*(d+T+1) ≤ n → 1000*2^(T+3)*(d+T+1) ≤ n →
    Fintype.card ι = n → Fintype.card α = n^2 →
    M.E = Set.univ → rk M Set.univ = n → HighGirth M n d →
    Layout c A → (∀ j, {i | P i j}.ncard ≤ d) → ¬ Solved M c →
    Nonempty (ReachData n d T M c A P)

end Rota.Girth
