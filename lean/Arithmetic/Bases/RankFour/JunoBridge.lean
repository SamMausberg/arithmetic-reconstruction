import Arithmetic.Bases.RankFour.JunoBridgeSat
import Arithmetic.Bases.RankFour.JunoCore

/-! The three-lift obstruction used in the rank-five argument. -/

noncomputable section
open Set
namespace Rota.Juno
open Rota.Delta

theorem finite_bridge : Logic.Deductions :=
  ⟨Logic.forced_good,Logic.forced_align,Logic.forced_two⟩

/-- If three bases, one per elementary lift of the same rank-two matroid,
have no rainbow repartition in those lifts, their projected entries are the
same three nonloop parallel classes. Every row works in at least two lifts. -/
theorem bridge_verified (α : Type*) [Finite α] : BridgeStatement α :=
  Logic.bridge_reduction finite_bridge α

theorem bridge {α : Type*} [Finite α]
    {N : Fin 3 → Rank α} {R : Rank α} {S : Fin 3 → Set α}
    (hR : R univ = 2) (hn : ∀ i, N i univ = 3) (hq : ∀ i, ∃ u, R = (N i).over {u})
    (hS : ∀ i, (N i).Base (S i)) (hbad : ¬ Rainbow3 N S) :
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → R {x,y} = 2) ∧
    (∀ i j, ∀ x ∈ S i, ∃ y ∈ S j, R {x,y} < 2) ∧
    (∀ i, ∃ j, j ≠ i ∧ (N j).Base (S i)) :=
  bridge_verified α hR hn hq hS hbad

end Rota.Juno
