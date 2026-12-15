import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c881 : List Certificate :=
  [⟨![7,15,25,27,31],[97,73,29,28,13,96,19,103,5,4,43,102],[2,36,56],18⟩]

private theorem c881_ok : c881.all check = true := by decide +kernel

private def c882 : List Certificate :=
  [⟨![7,15,27,29,30],[29,2,3,28,4,26,5,27,8,52,48,7],[91,49,220,116],16⟩]

private theorem c882_ok : c882.all check = true := by decide +kernel

def packet50 : List Verified :=
  [⟨c881, c881_ok⟩,
   ⟨c882, c882_ok⟩]

end Rota.Field5.Binary
