import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c696 : List Certificate :=
  [⟨![3,5,14,23,30],[28,96,18,12,26,25,4,72,1,49,24,7],[86,52,360],268⟩,
   ⟨![3,5,14,24,25],[25,1,24,7,6,29,28,73,31,98,0,96],[376,392,0,240],18⟩,
   ⟨![3,5,14,24,26],[25,7,24,6,0,28,44,49,48,29,31,2],[48,83,376],16⟩,
   ⟨![3,5,14,24,31],[25,1,28,24,29,48,49,7,6,44,98,4],[376,408,20],41⟩,
   ⟨![3,5,14,25,27],[49,48,97,25,96,24,6,7,72,98,73,18],[424,388,22],52⟩]

private theorem c696_ok : c696.all check = true := by decide +kernel

private def c701 : List Certificate :=
  [⟨![3,5,14,25,30],[48,49,25,28,24,97,96,7,26,1,72,6],[8,86,110],48⟩,
   ⟨![3,5,14,26,27],[1,25,0,7,24,6,49,18,20,12,96,28],[0,376,394],48⟩,
   ⟨![3,5,14,26,29],[25,24,1,28,49,72,48,6,4,29,0,7],[6,86,110],84⟩,
   ⟨![3,5,14,26,30],[1,4,25,24,5,7,6,12,18,29,20,17],[32,64],94⟩]

private theorem c701_ok : c701.all check = true := by decide +kernel

private def c705 : List Certificate :=
  [⟨![3,5,14,27,31],[25,72,49,48,96,12,28,24,1,18,7,6],[14,48,70],16⟩,
   ⟨![3,5,14,30,31],[24,25,28,26,2,0,4,18,1,12,7,6],[6,472,484],35⟩]

private theorem c705_ok : c705.all check = true := by decide +kernel

private def c707 : List Certificate :=
  [⟨![3,5,15,23,25],[73,96,49,72,48,24,27,25,26,74,7,12],[60,90,110,0],120⟩,
   ⟨![3,5,15,23,26],[96,72,49,18,12,7,48,25,27,73,26,24],[98,196,156],228⟩]

private theorem c707_ok : c707.all check = true := by decide +kernel

private def c709 : List Certificate :=
  [⟨![3,5,15,23,31],[96,72,49,28,18,48,73,25,12,7,27,101],[110,2,94,376],114⟩,
   ⟨![3,5,15,24,25],[25,7,24,6,1,72,97,28,29,30,31,0],[2,376,388],35⟩,
   ⟨![3,5,15,24,26],[25,1,6,24,49,48,7,0,29,28,31,18],[48,90,424,456],16⟩]

private theorem c709_ok : c709.all check = true := by decide +kernel

private def c712 : List Certificate :=
  [⟨![3,5,15,24,31],[25,48,49,29,28,7,96,6,97,1,72,19],[4,240,268,236],212⟩,
   ⟨![3,5,15,25,27],[48,49,97,96,25,24,72,6,7,73,18,98],[408,368,26],48⟩,
   ⟨![3,5,15,25,30],[48,49,97,96,25,72,28,24,7,6,29,73],[78,102,94,0],94⟩]

private theorem c712_ok : c712.all check = true := by decide +kernel

def packet30 : List Verified :=
  [⟨c696, c696_ok⟩,
   ⟨c701, c701_ok⟩,
   ⟨c705, c705_ok⟩,
   ⟨c707, c707_ok⟩,
   ⟨c709, c709_ok⟩,
   ⟨c712, c712_ok⟩]

end Rota.Field5.Binary
