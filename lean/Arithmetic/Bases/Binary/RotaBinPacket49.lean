import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c878 : List Certificate :=
  [⟨![7,11,29,30,31],[26,5,27,28,1,0,25,3,20,100,103,42],[6,177,198,472],33⟩]

private theorem c878_ok : c878.all check = true := by decide +kernel

private def c879 : List Certificate :=
  [⟨![7,15,23,25,27],[49,24,7,0,48,25,30,55,6,31,1,54],[138,172,392,244],18⟩]

private theorem c879_ok : c879.all check = true := by decide +kernel

private def c880 : List Certificate :=
  [⟨![7,15,23,27,29],[49,24,0,7,48,25,16,76,1,6,29,52],[14,172,148],35⟩]

private theorem c880_ok : c880.all check = true := by decide +kernel

def packet49 : List Verified :=
  [⟨c878, c878_ok⟩,
   ⟨c879, c879_ok⟩,
   ⟨c880, c880_ok⟩]

end Rota.Field5.Binary
