import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c857 : List Certificate :=
  [⟨![7,11,13,22,31],[4,28,42,102,1,26,25,2,52,14,18,36],[95,424,451],48⟩]

private theorem c857_ok : c857.all check = true := by decide +kernel

private def c858 : List Certificate :=
  [⟨![7,11,13,23,30],[28,4,1,26,2,25,74,14,36,78,42,50],[6,296,274],440⟩]

private theorem c858_ok : c858.all check = true := by decide +kernel

private def c859 : List Certificate :=
  [⟨![7,11,13,23,31],[4,28,102,1,2,26,42,74,25,78,14,36],[14,177,205,79],33⟩]

private theorem c859_ok : c859.all check = true := by decide +kernel

private def c860 : List Certificate :=
  [⟨![7,11,15,19,29],[25,4,28,14,78,36,74,1,60,52,55,98],[14,46,102,56],16⟩]

private theorem c860_ok : c860.all check = true := by decide +kernel

private def c861 : List Certificate :=
  [⟨![7,11,15,21,23],[4,28,52,10,102,2,50,8,26,42,108,66],[14,312,323],98⟩]

private theorem c861_ok : c861.all check = true := by decide +kernel

private def c862 : List Certificate :=
  [⟨![7,11,15,21,27],[102,42,4,108,28,66,27,98,3,25,26,2],[14,240,271,254],20⟩]

private theorem c862_ok : c862.all check = true := by decide +kernel

def packet45 : List Verified :=
  [⟨c857, c857_ok⟩,
   ⟨c858, c858_ok⟩,
   ⟨c859, c859_ok⟩,
   ⟨c860, c860_ok⟩,
   ⟨c861, c861_ok⟩,
   ⟨c862, c862_ok⟩]

end Rota.Field5.Binary
