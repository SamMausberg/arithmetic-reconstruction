import Arithmetic.Bases.FinalRow.RotaSixData
import Arithmetic.Bases.FinalRow.RotaSixAlternate

namespace Rota.Six

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem totals_eq : totals atoms = (true,16,16,16) := by
  rw [atoms_eq]
  decide +kernel

theorem odd_case {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {X Y : Mat K}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (h : Failure X Y) : False :=
  odd_impossible h2 hx totals_eq (Frame.ofMatrix Y hy) (obtain_relations hy h 0)

end Rota.Six
