import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c786 : List Certificate :=
  [⟨![3,7,13,26,31],[1,25,28,0,4,24,96,49,18,72,7,6],[66,34,90],16⟩,
   ⟨![3,7,13,27,29],[25,24,28,72,26,1,74,77,4,0,49,48],[86,52,22],24⟩]

private theorem c786_ok : c786.all check = true := by decide +kernel

private def c788 : List Certificate :=
  [⟨![3,7,13,27,30],[25,1,28,24,72,0,4,12,26,2,49,48],[66,204,112],37⟩,
   ⟨![3,7,13,28,29],[26,28,25,4,0,1,2,48,96,49,51,50],[70,188,132,395],33⟩]

private theorem c788_ok : c788.all check = true := by decide +kernel

private def c790 : List Certificate :=
  [⟨![3,7,13,28,30],[0,25,4,24,28,1,26,2,96,49,48,52],[440,52,376],35⟩,
   ⟨![3,7,13,29,31],[26,25,28,24,96,4,1,0,2,101,98,72],[70,90,440,33],18⟩]

private theorem c790_ok : c790.all check = true := by decide +kernel

private def c792 : List Certificate :=
  [⟨![3,7,13,30,31],[25,24,26,28,1,2,4,0,96,18,72,49],[472,86,376,172],16⟩]

private theorem c792_ok : c792.all check = true := by decide +kernel

private def c793 : List Certificate :=
  [⟨![3,7,15,23,25],[24,27,72,49,25,26,74,73,51,48,0,3],[98,86,60,35],45⟩]

private theorem c793_ok : c793.all check = true := by decide +kernel

private def c794 : List Certificate :=
  [⟨![3,7,15,23,29],[28,26,25,4,49,72,2,1,24,12,7,3],[49,98,32,204],18⟩,
   ⟨![3,7,15,24,29],[25,1,24,29,28,4,48,0,5,49,7,6],[240,284,376],16⟩]

private theorem c794_ok : c794.all check = true := by decide +kernel

def packet36 : List Verified :=
  [⟨c786, c786_ok⟩,
   ⟨c788, c788_ok⟩,
   ⟨c790, c790_ok⟩,
   ⟨c792, c792_ok⟩,
   ⟨c793, c793_ok⟩,
   ⟨c794, c794_ok⟩]

end Rota.Field5.Binary
