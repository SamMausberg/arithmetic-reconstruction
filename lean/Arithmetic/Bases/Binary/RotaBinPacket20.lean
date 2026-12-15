import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c517 : List Certificate :=
  [⟨![1,7,15,23,26],[42,24,57,27,80,72,33,25,49,38,26,62],[106,2,82,112],39⟩]

private theorem c517_ok : c517.all check = true := by decide +kernel

private def c518 : List Certificate :=
  [⟨![1,7,15,23,27],[42,72,49,102,57,80,25,27,62,55,24,87],[10,102,83,120],39⟩]

private theorem c518_ok : c518.all check = true := by decide +kernel

private def c519 : List Certificate :=
  [⟨![1,7,15,25,27],[25,104,49,48,54,55,24,31,44,68,80,110],[6,376,395],16⟩,
   ⟨![1,7,15,26,30],[25,28,24,29,48,49,31,30,55,54,44,35],[10,140,126],146⟩]

private theorem c519_ok : c519.all check = true := by decide +kernel

private def c521 : List Certificate :=
  [⟨![1,7,15,26,31],[25,28,24,48,49,104,29,55,44,54,96,58],[10,472,493],37⟩]

private theorem c521_ok : c521.all check = true := by decide +kernel

private def c522 : List Certificate :=
  [⟨![1,7,15,27,30],[25,28,24,49,72,48,54,55,29,83,31,30],[2,408,431,195],16⟩]

private theorem c522_ok : c522.all check = true := by decide +kernel

private def c523 : List Certificate :=
  [⟨![1,7,15,27,31],[25,28,104,49,48,72,55,96,54,80,83,81],[236,180,37,50],16⟩]

private theorem c523_ok : c523.all check = true := by decide +kernel

private def c524 : List Certificate :=
  [⟨![1,14,22,26,28],[49,29,48,73,74,24,28,53,72,63,89,31],[304,348,26],20⟩,
   ⟨![1,14,22,26,29],[98,100,99,114,110,76,24,49,73,74,52,25],[184,220,16,329],33⟩]

private theorem c524_ok : c524.all check = true := by decide +kernel

private def c526 : List Certificate :=
  [⟨![1,14,22,26,30],[76,49,24,52,29,99,100,98,105,72,110,50],[472,444,24],254⟩]

private theorem c526_ok : c526.all check = true := by decide +kernel

def packet20 : List Verified :=
  [⟨c517, c517_ok⟩,
   ⟨c518, c518_ok⟩,
   ⟨c519, c519_ok⟩,
   ⟨c521, c521_ok⟩,
   ⟨c522, c522_ok⟩,
   ⟨c523, c523_ok⟩,
   ⟨c524, c524_ok⟩,
   ⟨c526, c526_ok⟩]

end Rota.Field5.Binary
