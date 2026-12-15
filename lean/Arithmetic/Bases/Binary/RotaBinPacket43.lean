import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c849 : List Certificate :=
  [⟨![7,11,13,15,23],[2,26,0,78,24,36,72,74,14,60,12,99,80,107,21,101,47,28,4,105,23,98,83,20],[6,38],16⟩]

private theorem c849_ok : c849.all check = true := by decide +kernel

private def c850 : List Certificate :=
  [⟨![7,11,13,15,30],[26,0,24,2,78,36,74,14,50,54,1,60,28,72,25,4,80,38,12,15],[264,87,360,35],22⟩]

private theorem c850_ok : c850.all check = true := by decide +kernel

def packet43 : List Verified :=
  [⟨c849, c849_ok⟩,
   ⟨c850, c850_ok⟩]

end Rota.Field5.Binary
