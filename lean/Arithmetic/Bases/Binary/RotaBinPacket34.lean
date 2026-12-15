import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c761 : List Certificate :=
  [⟨![3,7,13,15,24],[24,0,26,74,2,14,80,27,25,1,3,72],[240,376,112],120⟩,
   ⟨![3,7,13,15,25],[24,26,74,0,2,72,25,27,48,101,73,50],[376,456,66],101⟩,
   ⟨![3,7,13,15,26],[0,24,2,26,14,74,12,72,48,1,25,3],[360,240,98,264],33⟩]

private theorem c761_ok : c761.all check = true := by decide +kernel

private def c764 : List Certificate :=
  [⟨![3,7,13,15,27],[24,26,0,2,72,101,74,48,96,99,25,12],[408,376,432,52],16⟩,
   ⟨![3,7,13,15,28],[26,24,28,25,0,2,72,1,4,77,75,74],[240,440,180],33⟩]

private theorem c764_ok : c764.all check = true := by decide +kernel

private def c766 : List Certificate :=
  [⟨![3,7,13,15,29],[24,26,72,28,25,0,2,74,77,48,101,75],[240,456,195],24⟩]

private theorem c766_ok : c766.all check = true := by decide +kernel

private def c767 : List Certificate :=
  [⟨![3,7,13,15,30],[24,26,2,0,72,12,28,25,1,4,48,77],[312,408,214],126⟩]

private theorem c767_ok : c767.all check = true := by decide +kernel

private def c768 : List Certificate :=
  [⟨![3,7,13,15,31],[26,24,72,0,2,101,28,25,48,77,74,12],[240,488,226],26⟩,
   ⟨![3,7,13,21,25],[24,28,96,25,51,4,98,3,72,49,101,2],[78,60,2,120],22⟩]

private theorem c768_ok : c768.all check = true := by decide +kernel

private def c770 : List Certificate :=
  [⟨![3,7,13,21,26],[96,28,24,26,18,25,4,0,49,51,101,2],[66,110,268],16⟩,
   ⟨![3,7,13,21,29],[28,96,26,24,4,49,1,72,52,77,51,101],[78,368,456,80],16⟩]

private theorem c770_ok : c770.all check = true := by decide +kernel

def packet34 : List Verified :=
  [⟨c761, c761_ok⟩,
   ⟨c764, c764_ok⟩,
   ⟨c766, c766_ok⟩,
   ⟨c767, c767_ok⟩,
   ⟨c768, c768_ok⟩,
   ⟨c770, c770_ok⟩]

end Rota.Field5.Binary
