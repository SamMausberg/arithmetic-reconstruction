import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c868 : List Certificate :=
  [⟨![7,11,19,28,29],[31,54,5,27,10,50,3,55,30,52,29,8],[14,184,204,180],22⟩]

private theorem c868_ok : c868.all check = true := by decide +kernel

private def c869 : List Certificate :=
  [⟨![7,11,19,29,30],[52,55,3,30,29,8,10,5,31,54,50,27,9,58,35,1,49,28,43,59],[46,52,106],296⟩]

private theorem c869_ok : c869.all check = true := by decide +kernel

private def c870 : List Certificate :=
  [⟨![7,11,21,26,28],[25,29,24,1,0,5,4,27,38,14,48,54],[14,188,206,466],234⟩]

private theorem c870_ok : c870.all check = true := by decide +kernel

private def c871 : List Certificate :=
  [⟨![7,11,21,26,31],[0,24,25,29,5,1,14,54,55,16,37,28],[66,360,280,298],26⟩]

private theorem c871_ok : c871.all check = true := by decide +kernel

private def c872 : List Certificate :=
  [⟨![7,11,21,27,29],[24,0,5,1,25,29,74,76,79,3,27,16],[328,454,112,440],20⟩]

private theorem c872_ok : c872.all check = true := by decide +kernel

private def c873 : List Certificate :=
  [⟨![7,11,21,27,31],[24,0,29,25,5,76,1,74,79,14,16,37],[6,38,23,225],16⟩]

private theorem c873_ok : c873.all check = true := by decide +kernel

def packet47 : List Verified :=
  [⟨c868, c868_ok⟩,
   ⟨c869, c869_ok⟩,
   ⟨c870, c870_ok⟩,
   ⟨c871, c871_ok⟩,
   ⟨c872, c872_ok⟩,
   ⟨c873, c873_ok⟩]

end Rota.Field5.Binary
