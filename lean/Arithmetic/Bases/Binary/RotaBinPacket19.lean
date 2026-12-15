import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c504 : List Certificate :=
  [⟨![1,7,11,28,31],[49,26,28,48,35,34,31,57,30,58,56,55],[14,177,206,45],22⟩,
   ⟨![1,7,11,29,30],[48,28,26,49,30,59,54,32,58,56,31,33],[6,184,198,190],33⟩]

private theorem c504_ok : c504.all check = true := by decide +kernel

private def c506 : List Certificate :=
  [⟨![1,7,11,29,31],[28,26,49,48,58,30,31,56,54,102,33,55],[14,34,30],18⟩,
   ⟨![1,7,14,22,26],[24,27,26,42,38,31,36,96,47,32,44,39],[82,148,186],468⟩]

private theorem c506_ok : c506.all check = true := by decide +kernel

private def c508 : List Certificate :=
  [⟨![1,7,14,22,27],[96,28,42,26,102,25,24,38,31,36,33,98],[82,4,98,120],80⟩,
   ⟨![1,7,14,23,26],[24,38,80,25,42,26,27,96,74,33,72,36],[90,180,154],18⟩]

private theorem c508_ok : c508.all check = true := by decide +kernel

private def c510 : List Certificate :=
  [⟨![1,7,14,23,27],[96,42,28,102,80,24,26,72,25,38,36,78],[4,98,94],33⟩,
   ⟨![1,7,14,25,26],[24,25,48,49,104,54,55,30,80,44,31,26],[6,140,118],101⟩]

private theorem c510_ok : c510.all check = true := by decide +kernel

private def c512 : List Certificate :=
  [⟨![1,7,14,25,27],[25,104,24,49,48,44,54,55,80,110,98,30],[6,38],24⟩,
   ⟨![1,7,14,26,30],[25,24,29,44,30,31,34,39,36,38,35,41],[0,96,85],18⟩]

private theorem c512_ok : c512.all check = true := by decide +kernel

private def c514 : List Certificate :=
  [⟨![1,7,14,26,31],[25,28,24,44,29,104,41,31,36,98,30,96],[10,236,212],35⟩,
   ⟨![1,7,14,27,30],[25,24,28,26,72,31,30,44,39,41,36,38],[0,236,212],18⟩]

private theorem c514_ok : c514.all check = true := by decide +kernel

private def c516 : List Certificate :=
  [⟨![1,7,14,27,31],[25,28,24,72,104,26,96,44,41,80,81,36],[0,392,368],140⟩]

private theorem c516_ok : c516.all check = true := by decide +kernel

def packet19 : List Verified :=
  [⟨c504, c504_ok⟩,
   ⟨c506, c506_ok⟩,
   ⟨c508, c508_ok⟩,
   ⟨c510, c510_ok⟩,
   ⟨c512, c512_ok⟩,
   ⟨c514, c514_ok⟩,
   ⟨c516, c516_ok⟩]

end Rota.Field5.Binary
