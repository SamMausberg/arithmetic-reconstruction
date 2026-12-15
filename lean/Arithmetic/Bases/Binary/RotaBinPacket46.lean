import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c863 : List Certificate :=
  [⟨![7,11,15,21,28],[26,1,28,2,4,25,52,3,50,27,8,55],[14,312,328],39⟩]

private theorem c863_ok : c863.all check = true := by decide +kernel

private def c864 : List Certificate :=
  [⟨![7,11,15,21,31],[4,28,102,52,2,25,1,26,10,42,50,55],[14,38,22],78⟩]

private theorem c864_ok : c864.all check = true := by decide +kernel

private def c865 : List Certificate :=
  [⟨![7,11,15,23,29],[4,28,2,26,1,25,74,50,14,52,8,78],[14,34,30],22⟩]

private theorem c865_ok : c865.all check = true := by decide +kernel

private def c866 : List Certificate :=
  [⟨![7,11,15,28,29],[4,26,0,28,25,1,2,24,52,55,10,50],[14,38,28],264⟩]

private theorem c866_ok : c866.all check = true := by decide +kernel

private def c867 : List Certificate :=
  [⟨![7,11,15,29,31],[28,2,1,4,24,25,0,26,52,55,50,102],[6,440,456,134],71⟩]

private theorem c867_ok : c867.all check = true := by decide +kernel

def packet46 : List Verified :=
  [⟨c863, c863_ok⟩,
   ⟨c864, c864_ok⟩,
   ⟨c865, c865_ok⟩,
   ⟨c866, c866_ok⟩,
   ⟨c867, c867_ok⟩]

end Rota.Field5.Binary
