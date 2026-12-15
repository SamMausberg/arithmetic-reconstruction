import Arithmetic.Bases.Triangles.RotaTriangleDef
import Arithmetic.Bases.Triangles.RotaTriangleSquare

/-! # Reference triangles removed to cover the missing edges -/
noncomputable section
namespace Rota.Triangle
variable {Γ : Type*}

/-- G is the graph to decompose, L a complete reference decomposition.
The triangles P₀ cover all missing edges together with the residual graph R. -/
structure Residual (n d K : ℕ) (L : Set (Tri Γ)) (G R : Graph Γ Γ Γ)
    (P₀ : Set (Tri Γ)) : Prop where
  balanced : R.Balanced
  da : ∀ x, R.da x ≤ K
  db : ∀ y, R.db y ≤ K
  dc : ∀ z, R.dc z ≤ K
  count : {p : Γ × Γ | R.ab p.1 p.2}.ncard ≤ 2*n*d
  incl : P₀ ⊆ L
  load : ∀ i x, {t ∈ P₀ | t i = x}.ncard ≤ K
  ab : ∀ x y, R.ab x y ↔ G.ab x y ∧ pair P₀ 0 x y
  bc : ∀ y z, R.bc y z ↔ G.bc y z ∧ pair P₀ 1 y z
  ca : ∀ z x, R.ca z x ↔ G.ca z x ∧ pair P₀ 2 z x
  delA : ∀ x y, ¬ G.ab x y → pair P₀ 0 x y
  delB : ∀ y z, ¬ G.bc y z → pair P₀ 1 y z
  delC : ∀ z x, ¬ G.ca z x → pair P₀ 2 z x

def ResidualAssertion (Γ : Type*) [Fintype Γ] : Prop :=
  ∀ (n d K : ℕ) (L : Set (Tri Γ)) (G : Graph (Fin n) (Fin n) (Fin n)),
    Square L → Fintype.card Γ = n → G.Balanced → G.Dense n d →
    100 ≤ K → 1200*K ≤ n → 100*n*d ≤ K^2 →
    ∃ (a b c : Γ ≃ Fin n) (R : Graph Γ Γ Γ) (P₀ : Set (Tri Γ)),
      Residual n d K L (G.pull a b c) R P₀

end Rota.Triangle
