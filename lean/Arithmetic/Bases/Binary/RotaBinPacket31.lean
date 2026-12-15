import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c715 : List Certificate :=
  [⟨![3,5,15,26,27],[49,25,6,7,24,96,1,18,73,12,0,19],[8,376,388],156⟩,
   ⟨![3,5,15,26,29],[72,48,49,25,24,28,73,96,6,7,29,12],[2,110,82],106⟩,
   ⟨![3,5,15,26,30],[25,24,28,7,1,6,29,72,49,48,4,12],[60,220,148],101⟩]

private theorem c715_ok : c715.all check = true := by decide +kernel

private def c718 : List Certificate :=
  [⟨![3,5,15,27,31],[72,48,49,96,97,25,73,28,6,12,7,18],[0,52,70,172],16⟩,
   ⟨![3,5,15,30,31],[72,49,24,26,25,28,7,6,18,73,12,2],[2,102,90],101⟩]

private theorem c718_ok : c718.all check = true := by decide +kernel

private def c720 : List Certificate :=
  [⟨![3,7,11,13,19],[26,48,2,24,50,8,0,96,101,97,18,99,27,19,53,23],[264,282,32,196],33⟩,
   ⟨![3,7,11,13,20],[48,6,24,30,0,26,28,53,77,72,50,54],[264,312,66,376,132],86⟩,
   ⟨![3,7,11,13,21],[48,24,6,26,53,50,72,0,28,77,2,30],[264,312,66],52⟩]

private theorem c720_ok : c720.all check = true := by decide +kernel

private def c723 : List Certificate :=
  [⟨![3,7,11,13,22],[6,48,12,72,26,24,2,0,50,8,11,4],[240,424,164,188],264⟩,
   ⟨![3,7,11,13,23],[48,6,26,24,72,12,53,50,2,0,8,28],[240,296,35,264],18⟩,
   ⟨![3,7,11,13,28],[48,26,2,27,53,29,51,24,6,50,5,3],[312,456,140],178⟩]

private theorem c723_ok : c723.all check = true := by decide +kernel

private def c726 : List Certificate :=
  [⟨![3,7,11,13,29],[48,26,53,27,24,50,51,29,2,6,72,0],[240,456,203],18⟩,
   ⟨![3,7,11,13,30],[48,26,6,2,50,53,24,72,27,8,0,3],[264,440,202,134],66⟩]

private theorem c726_ok : c726.all check = true := by decide +kernel

private def c728 : List Certificate :=
  [⟨![3,7,11,13,31],[48,26,2,6,27,50,53,72,24,11,3,51],[312,360,32,82],16⟩,
   ⟨![3,7,11,19,29],[49,28,72,4,7,48,77,26,73,25,52,13],[296,244,42,210,70],16⟩]

private theorem c728_ok : c728.all check = true := by decide +kernel

def packet31 : List Verified :=
  [⟨c715, c715_ok⟩,
   ⟨c718, c718_ok⟩,
   ⟨c720, c720_ok⟩,
   ⟨c723, c723_ok⟩,
   ⟨c726, c726_ok⟩,
   ⟨c728, c728_ok⟩]

end Rota.Field5.Binary
