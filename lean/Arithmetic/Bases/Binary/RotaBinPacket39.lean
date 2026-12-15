import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c817 : List Certificate :=
  [⟨![3,13,15,23,29],[52,72,74,50,98,49,73,76,48,96,28,12],[204,226,22],33⟩]

private theorem c817_ok : c817.all check = true := by decide +kernel

private def c818 : List Certificate :=
  [⟨![3,13,15,23,30],[72,74,52,98,10,14,12,49,50,20,7,8],[188,212,33],202⟩]

private theorem c818_ok : c818.all check = true := by decide +kernel

private def c819 : List Certificate :=
  [⟨![3,13,15,23,31],[98,72,74,52,96,50,49,20,12,14,10,28],[234,204,28],16⟩]

private theorem c819_ok : c819.all check = true := by decide +kernel

private def c820 : List Certificate :=
  [⟨![3,13,21,25,28],[48,76,24,73,28,100,96,75,10,6,1,5],[2,462,444,14,390,380,112],188⟩,
   ⟨![3,13,21,25,29],[24,49,76,73,52,96,99,72,7,16,0,14],[14,204,184,206,332,380,394,372,394,316],48⟩]

private theorem c820_ok : c820.all check = true := by decide +kernel

private def c822 : List Certificate :=
  [⟨![3,13,21,25,30],[96,24,100,76,49,48,74,73,25,29,52,75],[78,60,184,304,380],16⟩,
   ⟨![3,13,21,25,31],[49,99,96,24,76,74,48,25,52,29,73,72],[78,60,184,304,380],16⟩]

private theorem c822_ok : c822.all check = true := by decide +kernel

private def c824 : List Certificate :=
  [⟨![3,13,21,26,28],[73,74,25,24,52,49,48,29,13,16,75,53],[372,60,432],67⟩,
   ⟨![3,13,21,26,29],[76,74,49,24,52,48,75,29,100,25,16,14],[372,332,194],16⟩]

private theorem c824_ok : c824.all check = true := by decide +kernel

private def c826 : List Certificate :=
  [⟨![3,13,21,26,30],[76,49,16,24,0,73,74,7,25,13,48,52],[332,194,370],16⟩,
   ⟨![3,13,21,26,31],[76,24,49,100,74,16,73,25,29,52,98,97],[188,316,370],390⟩]

private theorem c826_ok : c826.all check = true := by decide +kernel

def packet39 : List Verified :=
  [⟨c817, c817_ok⟩,
   ⟨c818, c818_ok⟩,
   ⟨c819, c819_ok⟩,
   ⟨c820, c820_ok⟩,
   ⟨c822, c822_ok⟩,
   ⟨c824, c824_ok⟩,
   ⟨c826, c826_ok⟩]

end Rota.Field5.Binary
