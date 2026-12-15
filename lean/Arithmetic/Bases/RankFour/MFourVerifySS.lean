import Arithmetic.Bases.RankFour.MFourEnd

/-! Checked resolution for the case of two identical splittings. -/
noncomputable section
open Set
namespace Rota.FourSlots.Table
open Resolution

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sameSame {α : Type*} [Finite α] (T : Table α)
    (hx : Mark T.Q T.x .same) (hy : Mark T.Q T.y .same) :
    Solves T.Q (range T.x) (range T.y) := by
  by_contra h
  kernel_resolution T.v using [T.left, T.parallel, T.step, T.avoid h,
    T.unit .same .same hx hy] from "Traces/MFourSS.res"

end Rota.FourSlots.Table
