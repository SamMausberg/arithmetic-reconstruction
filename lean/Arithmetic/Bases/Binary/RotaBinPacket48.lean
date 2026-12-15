import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c874 : List Certificate :=
  [⟨![7,11,23,29,30],[3,24,1,29,25,0,5,27,8,52,55,30],[53,38],106⟩]

private theorem c874_ok : c874.all check = true := by decide +kernel

private def c875 : List Certificate :=
  [⟨![7,11,23,29,31],[1,3,5,0,24,25,29,27,52,50,55,98],[6,38,112],30⟩]

private theorem c875_ok : c875.all check = true := by decide +kernel

private def c876 : List Certificate :=
  [⟨![7,11,28,29,30],[28,24,26,1,3,25,4,2,76,79,43,22],[6,184,204,440],16⟩]

private theorem c876_ok : c876.all check = true := by decide +kernel

private def c877 : List Certificate :=
  [⟨![7,11,28,29,31],[4,29,3,27,5,25,24,2,100,103,98,102],[14,184,196],176⟩]

private theorem c877_ok : c877.all check = true := by decide +kernel

def packet48 : List Verified :=
  [⟨c874, c874_ok⟩,
   ⟨c875, c875_ok⟩,
   ⟨c876, c876_ok⟩,
   ⟨c877, c877_ok⟩]

end Rota.Field5.Binary
