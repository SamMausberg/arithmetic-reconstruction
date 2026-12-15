import Arithmetic.Bases.RepeatedPoints.RotaFullTemplate
import Arithmetic.Bases.RepeatedPoints.RotaFullCut
import Arithmetic.Bases.RepeatedPoints.RotaFullActive
import Arithmetic.Bases.RepeatedPoints.RotaFullSpecial
import Arithmetic.Bases.RepeatedPoints.RotaFullDelivery
import Arithmetic.Bases.RepeatedPoints.RotaFullCompleted
import Arithmetic.Bases.RepeatedPoints.RotaFullBlocksPlan
/-! Completing the simultaneous allocation to all blocks. -/

noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {T : Block L h → ι → Set β}

theorem blocks (β ι : Type*) [Fintype β] [Fintype ι] : BlocksAssertion β ι := by
  intro M B n d L h k m X
  obtain ⟨Y⟩ := template X
  obtain ⟨_,hA⟩ := active (cut β ι) X Y
  obtain ⟨_,hS⟩ := special X Y hA
  obtain ⟨D⟩ := delivery hS
  obtain ⟨T,hC⟩ := completed hS D
  exact ⟨T,hC.plan hS,hC.spread hS⟩

end Rota.Full
