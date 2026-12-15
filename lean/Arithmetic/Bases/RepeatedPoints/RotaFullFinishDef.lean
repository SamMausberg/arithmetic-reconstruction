import Arithmetic.Bases.RepeatedPoints.RotaFullTemplates
import Arithmetic.Bases.RepeatedPoints.RotaFullMoveDef

/-! The block data used in final assembly. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

def BlocksAssertion (β ι : Type*) [Fintype β] [Fintype ι] : Prop :=
  ∀ {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ} (X : Config M B n d L h k m),
    ∃ T, Plan X T ∧
      ∀ s : Block L h, ∀ G, Closed M G → G ⊆ X.F s.1.1 →
        common (T s) (X.size s) ∩ X.F s.1.1 ⊆ G →
        10^8 * X.size s * min (10*d) (rk M (X.F s.1.1) - rk M G)
          ≤ outside (T s) (X.A s.1.1) G

end Rota.Full
