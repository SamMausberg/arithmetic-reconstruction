import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c807 : List Certificate :=
  [⟨![3,12,23,29,31],[48,49,100,52,50,7,10,8,6,22,76,97],[56,180,120],358⟩,
   ⟨![3,13,15,21,28],[50,52,98,48,26,7,10,28,25,74,72,73],[184,196,0,116],28⟩]

private theorem c807_ok : c807.all check = true := by decide +kernel

private def c809 : List Certificate :=
  [⟨![3,13,15,21,29],[52,98,50,74,96,48,28,72,10,25,26,76],[188,202,240,462],132⟩,
   ⟨![3,13,15,21,30],[52,98,49,50,96,28,72,74,10,26,25,48],[180,234,39],16⟩]

private theorem c809_ok : c809.all check = true := by decide +kernel

private def c811 : List Certificate :=
  [⟨![3,13,15,21,31],[98,52,96,50,49,28,72,74,10,51,26,25],[180,234,41],18⟩,
   ⟨![3,13,15,22,28],[49,7,52,50,8,10,14,26,28,12,25,9],[181,213,174],70⟩]

private theorem c811_ok : c811.all check = true := by decide +kernel

private def c813 : List Certificate :=
  [⟨![3,13,15,22,29],[52,72,98,74,50,49,10,28,96,48,26,25],[204,226],18⟩,
   ⟨![3,13,15,22,30],[10,7,8,20,4,52,12,14,9,18,1,2],[185,212,2,196,252],16⟩]

private theorem c813_ok : c813.all check = true := by decide +kernel

private def c815 : List Certificate :=
  [⟨![3,13,15,22,31],[52,20,98,10,96,18,14,50,12,4,74,72],[52,90,26],35⟩]

private theorem c815_ok : c815.all check = true := by decide +kernel

private def c816 : List Certificate :=
  [⟨![3,13,15,23,28],[50,72,52,49,74,48,73,76,8,7,10,12],[78,110,18],144⟩]

private theorem c816_ok : c816.all check = true := by decide +kernel

def packet38 : List Verified :=
  [⟨c807, c807_ok⟩,
   ⟨c809, c809_ok⟩,
   ⟨c811, c811_ok⟩,
   ⟨c813, c813_ok⟩,
   ⟨c815, c815_ok⟩,
   ⟨c816, c816_ok⟩]

end Rota.Field5.Binary
