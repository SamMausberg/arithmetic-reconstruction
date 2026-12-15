import Arithmetic.Bases.LabelledGirth.RotaGirthParams
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Pi

/-! Common interfaces in the high-girth argument. -/
noncomputable section

namespace Rota.Girth

variable {α ι : Type*}

def rk (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

def Closed (M : Matroid α) (X : Set α) : Prop := M.closure X = X

def HighGirth (M : Matroid α) (n d : ℕ) : Prop :=
  ∀ X : Set α, X.ncard ≤ n - d → M.Indep X

def Layout (c : α → ι) (A : ι → ι → α) : Prop :=
  Function.Bijective (Function.uncurry A) ∧ ∀ i j, c (A i j) = i

def Solved (M : Matroid α) (c : α → ι) : Prop :=
  ∃ A : ι → ι → α, Layout c A ∧ ∀ j, M.IsBase (Set.range fun i ↦ A i j)

/-- Labels movable to column j through their own row. -/
def movable (A : ι → ι → α) (P : ι → ι → Prop) (j : ι) : Set α :=
  {x | ∃ i k, A i k = x ∧ ¬ P i j ∧ ¬ P i k}

def LocalAssertion (α ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ (n d a : ℕ) (M : Matroid α) (c : α → ι) (A : ι → ι → α) (P : ι → ι → Prop),
    0 < d → 1000 ≤ a → 100 * a * d ≤ n →
    Fintype.card ι = n → Fintype.card α = n ^ 2 →
    M.E = Set.univ → rk M Set.univ = n → HighGirth M n d →
    (∀ i, M.IsBase {x | c x = i}) → Layout c A →
    (∀ j, a * {i | P i j}.ncard ≤ 3 * n) → ¬ Solved M c →
    ∃ (j : ι) (H : Set α), Closed M H ∧ rk M H < n ∧
      (∀ i, P i j → A i j ∈ H) ∧
      a * (movable A P j \ H).ncard ≤ (2 * a + 20) * d * n

def Spread (M : Matroid α) (F Z : Set α) (n d p : ℕ) : Prop :=
  ∀ G : Set α, G ⊆ F → Closed M G → n - d ≤ rk M G →
    p * (rk M F - rk M G) ≤ ((F \ G) \ Z).ncard

def Candidates (M : Matroid α) (F Z Q : Set α) (s₀ s : ℕ) : Set (Set α) :=
  {H | H ⊆ F ∧ Closed M H ∧ rk M H + 1 = rk M F ∧
    (Q \ H).ncard ≤ s₀ ∧ ((F \ H) \ Z).ncard ≤ s}

def CountAssertion (α : Type*) [Fintype α] : Prop :=
  ∀ (n d a b p s₀ : ℕ) (t : ℝ) (M : Matroid α) (F Z Q : Set α) (s : ℕ),
    Params n d a b p s₀ t → Fintype.card α = n ^ 2 →
    M.E = Set.univ → rk M Set.univ = n → HighGirth M n d →
    Closed M F → n - d ≤ rk M F → Spread M F Z n d p →
    Q ⊆ F \ Z → threshold n a ≤ (Q.ncard : ℝ) →
    (Candidates M F Z Q s₀ s).ncard ≤ familySize n d p s

end Rota.Girth
