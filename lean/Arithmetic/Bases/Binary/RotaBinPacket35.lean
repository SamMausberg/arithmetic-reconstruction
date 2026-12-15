import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c772 : List Certificate :=
  [⟨![3,7,13,21,30],[28,96,26,25,4,2,1,24,49,72,18,101],[78,248,328,120],18⟩,
   ⟨![3,7,13,22,25],[24,96,74,18,28,25,26,0,72,1,51,2],[98,74,24],50⟩,
   ⟨![3,7,13,22,29],[28,96,4,25,26,1,24,2,18,72,49,0],[86,344,248],16⟩]

private theorem c772_ok : c772.all check = true := by decide +kernel

private def c775 : List Certificate :=
  [⟨![3,7,13,23,24],[24,0,27,74,3,26,25,14,73,2,72,80],[2,132,118],47⟩,
   ⟨![3,7,13,23,27],[96,18,24,28,74,72,25,26,49,4,0,101],[110,66,16],43⟩]

private theorem c775_ok : c775.all check = true := by decide +kernel

private def c777 : List Certificate :=
  [⟨![3,7,13,23,28],[28,25,26,72,1,2,24,4,0,74,77,96],[94,312,284],250⟩,
   ⟨![3,7,13,23,31],[96,28,25,4,72,26,18,24,2,1,49,77],[106,70,24],35⟩]

private theorem c777_ok : c777.all check = true := by decide +kernel

private def c779 : List Certificate :=
  [⟨![3,7,13,24,29],[25,1,28,29,4,0,49,98,48,104,53,52],[10,196,188],70⟩,
   ⟨![3,7,13,24,30],[25,1,24,4,0,5,28,29,48,49,98,6],[82,48,240,316],16⟩,
   ⟨![3,7,13,25,27],[25,24,98,1,48,49,28,96,0,26,74,72],[48,94],30⟩]

private theorem c779_ok : c779.all check = true := by decide +kernel

private def c782 : List Certificate :=
  [⟨![3,7,13,25,28],[25,28,26,0,1,5,49,72,48,98,53,75],[78,120,196],184⟩,
   ⟨![3,7,13,25,31],[25,98,28,24,1,49,48,72,26,96,4,0],[86,60,26],35⟩]

private theorem c782_ok : c782.all check = true := by decide +kernel

private def c784 : List Certificate :=
  [⟨![3,7,13,26,27],[1,25,0,24,6,7,49,48,20,96,98,18],[2,142,112],33⟩,
   ⟨![3,7,13,26,28],[25,28,1,4,24,0,5,26,12,49,6,7],[188,312,368],220⟩]

private theorem c784_ok : c784.all check = true := by decide +kernel

def packet35 : List Verified :=
  [⟨c772, c772_ok⟩,
   ⟨c775, c775_ok⟩,
   ⟨c777, c777_ok⟩,
   ⟨c779, c779_ok⟩,
   ⟨c782, c782_ok⟩,
   ⟨c784, c784_ok⟩]

end Rota.Field5.Binary
