import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c851 : List Certificate :=
  [⟨![7,11,13,15,31],[0,26,24,2,74,78,36,14,50,54,60,80,72,1,28,25,4,107,99,83],[6,296,280,234],16⟩]

private theorem c851_ok : c851.all check = true := by decide +kernel

private def c852 : List Certificate :=
  [⟨![7,11,13,19,22],[78,36,12,72,42,14,60,28,26,2,74,52],[6,280,296,419],16⟩]

private theorem c852_ok : c852.all check = true := by decide +kernel

private def c853 : List Certificate :=
  [⟨![7,11,13,19,23],[78,36,102,42,98,20,28,60,14,4,52,74],[180,38,228],126⟩]

private theorem c853_ok : c853.all check = true := by decide +kernel

private def c854 : List Certificate :=
  [⟨![7,11,13,19,28],[28,1,14,36,74,25,78,4,12,77,75,83],[14,312,323,226],58⟩]

private theorem c854_ok : c854.all check = true := by decide +kernel

private def c855 : List Certificate :=
  [⟨![7,11,13,19,29],[25,14,36,28,4,1,78,74,12,38,98,102],[76,150,225,392],24⟩]

private theorem c855_ok : c855.all check = true := by decide +kernel

private def c856 : List Certificate :=
  [⟨![7,11,13,22,30],[28,4,26,1,25,2,42,52,14,3,27,36],[90,53,472],402⟩]

private theorem c856_ok : c856.all check = true := by decide +kernel

def packet44 : List Verified :=
  [⟨c851, c851_ok⟩,
   ⟨c852, c852_ok⟩,
   ⟨c853, c853_ok⟩,
   ⟨c854, c854_ok⟩,
   ⟨c855, c855_ok⟩,
   ⟨c856, c856_ok⟩]

end Rota.Field5.Binary
