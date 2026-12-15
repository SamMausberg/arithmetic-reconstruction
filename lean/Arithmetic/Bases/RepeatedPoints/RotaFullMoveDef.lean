import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-! Single-block completion with active rows. -/
noncomputable section
open scoped Classical

namespace Rota.Full
open Set Girth

/-- The spread condition on common names only needs those contained in the flat. -/
def MoveAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ (M : Matroid β) (T : ι → Set β) (n d b : ℕ)
    (A : Set ι) (F : Set β) (X : ι → Fin b → β),
    b ≤ n → Mobile M T n d b A F →
    (∀ G, Closed M G → G ⊆ F → common T b ∩ F ⊆ G →
      10^8 * b * min (10*d) (rk M F - rk M G) ≤ outside T A G) →
    Fixed M T b A F X →
    ∃ Y : ι → Fin b → β, Arranged T Y ∧ ∀ j, M.IsBase (range fun i ↦ Y i j)

end Rota.Full
