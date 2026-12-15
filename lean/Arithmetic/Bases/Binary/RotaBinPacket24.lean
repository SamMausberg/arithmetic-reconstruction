import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c571 : List Certificate :=
  [⟨![3,5,7,11,29],[48,72,73,49,97,6,24,75,74,53,7,13],[328,66,240],188⟩,
   ⟨![3,5,7,11,30],[48,97,6,24,72,73,49,12,7,0,13,74],[376,328,204],70⟩,
   ⟨![3,5,7,11,31],[48,97,6,49,72,24,73,12,13,0,19,7],[98,74,240,364],33⟩]

private theorem c571_ok : c571.all check = true := by decide +kernel

private def c574 : List Certificate :=
  [⟨![3,5,7,14,22],[0,48,8,11,2,19,26,50,53,72,21,5,97,29,14,12,38,45,74,32,35,43,36,62,10,28,17,22],[112,212,82],98⟩]

private theorem c574_ok : c574.all check = true := by decide +kernel

private def c575 : List Certificate :=
  [⟨![3,5,7,14,23],[48,6,24,97,0,72,53,8,19,99,21,50,11,26,29,12,74,111,45,73,96,69,14,2,22,27,13,101],[112,212],80⟩,
   ⟨![3,5,7,14,24],[26,32,8,7,25,49,48,50,24,6,27,1],[48,240,316,264],67⟩]

private theorem c575_ok : c575.all check = true := by decide +kernel

private def c577 : List Certificate :=
  [⟨![3,5,7,14,25],[48,49,50,26,72,73,97,24,6,7,25,8,99,27,96,12],[48,264,332],82⟩,
   ⟨![3,5,7,14,26],[6,8,48,24,26,50,7,0,97,21,19,49,25,13,30,27],[48,312],248⟩,
   ⟨![3,5,7,14,27],[48,97,6,24,49,19,99,26,50,8,21,7,72,73,25,12,27,13,96,69],[48,264],332⟩]

private theorem c577_ok : c577.all check = true := by decide +kernel

private def c580 : List Certificate :=
  [⟨![3,5,7,14,30],[6,48,24,8,0,11,29,97,26,30,19,5,21,27,9,53],[2,240],268⟩,
   ⟨![3,5,7,14,31],[48,6,24,97,49,26,53,72,29,73,19,0,21,8,99,11,27,9,13,12],[52,264],332⟩]

private theorem c580_ok : c580.all check = true := by decide +kernel

private def c582 : List Certificate :=
  [⟨![3,5,7,15,23],[48,97,72,6,50,53,99,74,73,12,29,96,19,26,8,11,86,14,111,69,35,28,38,13],[240,360],97⟩,
   ⟨![3,5,7,15,24],[49,48,6,7,25,26,73,50,72,97,8,27],[48,98,264],348⟩]

private theorem c582_ok : c582.all check = true := by decide +kernel

private def c584 : List Certificate :=
  [⟨![3,5,7,15,25],[48,49,72,73,97,6,24,26,7,50,25,96,99,86,27,87],[2,98,84],16⟩,
   ⟨![3,5,7,15,26],[48,97,6,49,24,7,73,72,26,25,50,0,19,13,12,99],[98,240],364⟩]

private theorem c584_ok : c584.all check = true := by decide +kernel

def packet24 : List Verified :=
  [⟨c571, c571_ok⟩,
   ⟨c574, c574_ok⟩,
   ⟨c575, c575_ok⟩,
   ⟨c577, c577_ok⟩,
   ⟨c580, c580_ok⟩,
   ⟨c582, c582_ok⟩,
   ⟨c584, c584_ok⟩]

end Rota.Field5.Binary
