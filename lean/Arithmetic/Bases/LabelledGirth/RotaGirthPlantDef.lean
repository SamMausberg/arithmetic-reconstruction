import Arithmetic.Bases.LabelledGirth.RotaGirthRank
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! Interfaces for the choice of flats and the initial arrangement. -/
noncomputable section
namespace Rota.Girth
variable {α ι : Type*}

/-- Labels already serving a quotient, or in the row block of column j. -/
def ignored (c : α → ι) (φ : ι → ι) (D : ι → Set α) (j : ι) : Set α :=
  (⋃ i, D i) ∪ {x | φ (c x) = φ j}

structure Seeds (n d a p : ℕ) (M : Matroid α) (c : α → ι) where
  block : ι → ι
  F : ι → Set α
  D : ι → Set α
  wide : ∀ j, 4 * d ≤ {i | block i = block j}.ncard
  common : ∀ i j, block i = block j → F i = F j
  closed : ∀ j, Closed M (F j)
  high : ∀ j, n - d ≤ rk M (F j)
  qrank : ∀ j, (M.contract (F j)).eRank = ↑(n - rk M (F j))
  row : ∀ i, D i ⊆ {x | c x = i}
  base : ∀ i, (M.contract (F i)).IsBase (D i)
  spread : ∀ j, Spread M (F j) (ignored c block D j) n d p
  size : ∀ j, a * (F j \ ignored c block D j).ncard + 3 * n ^ 2 ≥ a * n ^ 2

def SeedAssertion (α ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ (n d a b p s₀ : ℕ) (t : ℝ) (M : Matroid α) (c : α → ι),
    Params n d a b p s₀ t → Fintype.card ι = n → Fintype.card α = n ^ 2 →
    M.E = Set.univ → rk M Set.univ = n → HighGirth M n d →
    (∀ i, M.IsBase {x | c x = i}) → Nonempty (Seeds n d a p M c)

structure PlantedData (n d a p : ℕ) (M : Matroid α) (c : α → ι) where
  F : ι → Set α
  Z : ι → Set α
  A : ι → ι → α
  P : ι → ι → Prop
  closed : ∀ j, Closed M (F j)
  high : ∀ j, n - d ≤ rk M (F j)
  spread : ∀ j, Spread M (F j) (Z j) n d p
  size : ∀ j, a * (F j \ Z j).ncard + 3 * n ^ 2 ≥ a * n ^ 2
  layout : Layout c A
  thin : ∀ j, {i | P i j}.ncard ≤ d
  planted : ∀ j, (M.contract (F j)).IsBase {x | ∃ i, P i j ∧ A i j = x}
  labelled : ∀ i k, P i k → ∀ j, A i k ∈ Z j
  forbidden : ∀ i j, P i j → ∀ x, c x = i → x ∈ Z j

def PlantAssertion (α ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ (n d a p : ℕ) (M : Matroid α) (c : α → ι),
    0 < d → Fintype.card ι = n → M.E = Set.univ → rk M Set.univ = n →
    (∀ i, M.IsBase {x | c x = i}) →
    Seeds n d a p M c → Nonempty (PlantedData n d a p M c)

end Rota.Girth
