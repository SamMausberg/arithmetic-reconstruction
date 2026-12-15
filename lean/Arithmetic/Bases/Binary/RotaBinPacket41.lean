import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c837 : List Certificate :=
  [⟨![3,13,23,27,31],[49,76,52,74,73,48,16,7,24,100,96,72],[494,112,364],41⟩]

private theorem c837_ok : c837.all check = true := by decide +kernel

private def c838 : List Certificate :=
  [⟨![3,13,23,28,29],[50,52,49,10,8,6,7,25,24,29,27,100],[308,0,322,180],24⟩,
   ⟨![3,13,23,28,30],[52,7,6,10,48,49,8,50,25,24,27,29],[184,212],22⟩]

private theorem c838_ok : c838.all check = true := by decide +kernel

private def c840 : List Certificate :=
  [⟨![3,13,23,29,31],[100,49,48,50,52,97,98,76,96,25,24,29],[134,56],195⟩]

private theorem c840_ok : c840.all check = true := by decide +kernel

private def c841 : List Certificate :=
  [⟨![3,13,23,30,31],[52,49,50,100,48,6,7,10,8,22,76,98],[484,202,284],308⟩]

private theorem c841_ok : c841.all check = true := by decide +kernel

private def c842 : List Certificate :=
  [⟨![3,15,23,28,29],[49,24,52,25,29,48,27,50,3,7,1,10],[462,494,18],45⟩]

private theorem c842_ok : c842.all check = true := by decide +kernel

private def c843 : List Certificate :=
  [⟨![3,15,23,29,31],[29,27,48,24,52,25,50,49,100,97,98,10],[494,244,236],18⟩]

private theorem c843_ok : c843.all check = true := by decide +kernel

def packet41 : List Verified :=
  [⟨c837, c837_ok⟩,
   ⟨c838, c838_ok⟩,
   ⟨c840, c840_ok⟩,
   ⟨c841, c841_ok⟩,
   ⟨c842, c842_ok⟩,
   ⟨c843, c843_ok⟩]

end Rota.Field5.Binary
