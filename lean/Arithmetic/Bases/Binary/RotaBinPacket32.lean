import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c730 : List Certificate :=
  [⟨![3,7,11,20,21],[28,52,26,10,4,2,50,8,34,96,56,51],[240,164,424],80⟩,
   ⟨![3,7,11,20,25],[51,9,27,3,28,96,49,52,101,26,57,33],[4,240,271],28⟩,
   ⟨![3,7,11,20,29],[51,49,52,26,28,2,7,9,10,4,25,50],[240,56,312],171⟩]

private theorem c730_ok : c730.all check = true := by decide +kernel

private def c733 : List Certificate :=
  [⟨![3,7,11,21,23],[26,28,2,96,4,18,72,52,101,50,12,49,10,8,7,48,23,6,98,25],[112,156,166],16⟩]

private theorem c733_ok : c733.all check = true := by decide +kernel

private def c734 : List Certificate :=
  [⟨![3,7,11,21,27],[96,51,72,18,49,26,101,27,7,12,2,28],[48,328,266],37⟩,
   ⟨![3,7,11,21,28],[28,26,49,50,51,27,25,2,7,52,4,3],[264,184,456,354],16⟩]

private theorem c734_ok : c734.all check = true := by decide +kernel

private def c736 : List Certificate :=
  [⟨![3,7,11,21,31],[26,49,28,96,4,18,2,7,101,52,72,51],[312,354,47],82⟩,
   ⟨![3,7,11,23,29],[26,28,49,96,72,4,2,7,12,18,48,52],[360,312],33⟩]

private theorem c736_ok : c736.all check = true := by decide +kernel

private def c738 : List Certificate :=
  [⟨![3,7,11,28,29],[26,28,49,48,51,7,50,25,4,24,2,6],[456,488,22],33⟩,
   ⟨![3,7,11,29,31],[48,49,28,26,96,6,2,4,7,72,18,27],[440,102,424],33⟩]

private theorem c738_ok : c738.all check = true := by decide +kernel

private def c740 : List Certificate :=
  [⟨![3,7,12,13,21],[2,72,24,101,0,29,78,48,107,99,28,1],[8,312,328,368],84⟩,
   ⟨![3,7,12,13,22],[26,2,101,12,0,24,72,23,78,47,1,28],[264,312,112,440,66],70⟩,
   ⟨![3,7,12,13,23],[26,101,2,24,23,0,72,99,107,47,12,25,21,28,98,1],[180,312,368],80⟩,
   ⟨![3,7,12,13,26],[24,0,14,101,26,2,23,74,28,4,1,47],[10,376,388],408⟩]

private theorem c740_ok : c740.all check = true := by decide +kernel

def packet32 : List Verified :=
  [⟨c730, c730_ok⟩,
   ⟨c733, c733_ok⟩,
   ⟨c734, c734_ok⟩,
   ⟨c736, c736_ok⟩,
   ⟨c738, c738_ok⟩,
   ⟨c740, c740_ok⟩]

end Rota.Field5.Binary
