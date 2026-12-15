import Arithmetic.Bases.RankFour.MFourAssembly
import Arithmetic.Bases.RankFour.MFourLift

/-! The arbitrary-matroid rank-four case of Rota's basis conjecture. -/
noncomputable section
open Set
namespace Rota.Delta.Rank

/-- A rank-four decomposition allowing arbitrary overlaps between input rows. -/
theorem rank_four {α : Type*} [Finite α] (R : Rank α) {E X Y Z : Set α}
    (hn : R univ = 4) (he : R.Base E) (hx : R.Base X) (hy : R.Base Y) (hz : R.Base Z) :
    ∃ a x y z : Fin 4 → α, range a = E ∧ range x = X ∧ range y = Y ∧ range z = Z ∧
      ∀ j, R {a j,x j,y j,z j} = 4 := by
  obtain ⟨a,x,ha,hx',hpair,hq⟩ := FourSlots.lift_two hn he hx
  obtain ⟨y,z,hy',hz',h⟩ := FourSlots.complete hq hn hy hz
  refine ⟨a,x,y,z,ha,hx',hy',hz',fun j ↦ ?_⟩
  have hh := R.over_add {a j,x j} {y j,z j}
  rw [h j,hpair j,insert_union,singleton_union] at hh
  exact hh.symm

end Rota.Delta.Rank
