import Arithmetic.Bases.RankFour.MFourEnd

/-! Checked resolution for the case of two crossed splittings. -/
noncomputable section
open Set
namespace Rota.FourSlots.Table
open Resolution

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem crossedCrossed {α : Type*} [Finite α] (T : Table α)
    (hx : Mark T.Q T.x .crossed) (hy : Mark T.Q T.y .crossed) :
    Solves T.Q (range T.x) (range T.y) := by
  by_contra h
  kernel_resolution T.v using [T.left, T.parallel, T.step, T.avoid h,
    T.unit .crossed .crossed hx hy] from "Traces/MFourCC.res"

end Rota.FourSlots.Table
