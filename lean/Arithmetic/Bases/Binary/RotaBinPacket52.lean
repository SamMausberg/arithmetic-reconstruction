import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c884 : List Certificate :=
  [⟨![15,23,27,29,31],[9,54,32,28,49,5,29,30,7,51,56,4],[494,110,372,426],50⟩]

private theorem c884_ok : c884.all check = true := by decide +kernel

def packet52 : List Verified :=
  [⟨c884, c884_ok⟩]

end Rota.Field5.Binary
