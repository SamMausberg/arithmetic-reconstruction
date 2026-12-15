import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c883 : List Certificate :=
  [⟨![7,15,27,29,31],[28,29,27,26,97,4,52,48,49,5,3,2],[2,83,101],58⟩]

private theorem c883_ok : c883.all check = true := by decide +kernel

def packet51 : List Verified :=
  [⟨c883, c883_ok⟩]

end Rota.Field5.Binary
