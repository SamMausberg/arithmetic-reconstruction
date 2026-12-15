import Arithmetic.Bases.FinalRow.RotaSixData
import Arithmetic.Bases.FinalRow.RotaSixDecode

namespace Rota.Six
open Bits

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem core_eq : fold atoms binaryLetter = fold core letter := by
  rw [atoms_eq]
  decide +kernel

theorem core_good : (fold core letter).isSome := by decide +kernel

theorem all_core {K : Type*} [Field K] (h2 : (2 : K) = 0) {X B : Mat K}
    (h : Relations X B) : AllCore X B :=
  fun r => core_relations h2 (h.reindex r) core_eq core_good

end Rota.Six
