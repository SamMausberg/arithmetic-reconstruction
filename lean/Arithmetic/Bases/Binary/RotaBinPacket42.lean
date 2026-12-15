import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c844 : List Certificate :=
  [⟨![7,11,13,14,19],[0,26,2,24,54,47,101,14,36,105,21,45],[42,328,344,180],195⟩]

private theorem c844_ok : c844.all check = true := by decide +kernel

private def c845 : List Certificate :=
  [⟨![7,11,13,14,23],[0,26,2,24,54,36,21,60,101,50,47,23],[6,312,34,360],22⟩]

private theorem c845_ok : c845.all check = true := by decide +kernel

private def c846 : List Certificate :=
  [⟨![7,11,13,14,31],[26,0,2,24,36,50,54,105,21,47,101,5],[100,149,206,46,178],163⟩]

private theorem c846_ok : c846.all check = true := by decide +kernel

private def c847 : List Certificate :=
  [⟨![7,11,13,15,19],[0,26,2,24,74,78,14,36,50,54,72,80,47,21,107,99,12,42,105,101],[280,312,82,112],16⟩]

private theorem c847_ok : c847.all check = true := by decide +kernel

private def c848 : List Certificate :=
  [⟨![7,11,13,15,22],[26,2,78,36,0,24,54,14,60,72,12,50,30,28,4,21,47,5,29,23,41,20,16,83],[149,264],419⟩]

private theorem c848_ok : c848.all check = true := by decide +kernel

def packet42 : List Verified :=
  [⟨c844, c844_ok⟩,
   ⟨c845, c845_ok⟩,
   ⟨c846, c846_ok⟩,
   ⟨c847, c847_ok⟩,
   ⟨c848, c848_ok⟩]

end Rota.Field5.Binary
