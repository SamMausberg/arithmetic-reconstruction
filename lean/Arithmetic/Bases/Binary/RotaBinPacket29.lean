import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c680 : List Certificate :=
  [⟨![3,5,11,28,30],[28,96,49,26,6,7,48,72,27,29,9,11],[56,82,212,120],180⟩,
   ⟨![3,5,11,29,31],[49,96,48,72,97,6,28,26,7,73,52,53],[74,90,35],26⟩,
   ⟨![3,5,11,30,31],[72,48,6,7,26,28,18,12,73,27,29,50],[74,48,1,90],24⟩]

private theorem c680_ok : c680.all check = true := by decide +kernel

private def c683 : List Certificate :=
  [⟨![3,5,14,15,22],[12,2,26,72,6,24,0,14,17,30,36,28],[264,472,228,376,86],161⟩,
   ⟨![3,5,14,15,23],[48,26,12,24,6,2,97,0,77,17,101,18],[360,2,344],248⟩,
   ⟨![3,5,14,15,24],[24,26,0,38,27,25,13,12,48,49,14,74],[240,376,112,172],16⟩,
   ⟨![3,5,14,15,25],[49,72,24,26,74,27,97,25,0,6,12,13],[392,102,472,196],110⟩]

private theorem c683_ok : c683.all check = true := by decide +kernel

private def c687 : List Certificate :=
  [⟨![3,5,14,15,26],[0,24,26,2,14,12,6,72,25,1,23,13],[328,472,172],98⟩,
   ⟨![3,5,14,15,27],[24,72,26,0,12,49,2,6,97,14,101,74,18,23,25,27],[408,376,16],84⟩]

private theorem c687_ok : c687.all check = true := by decide +kernel

private def c689 : List Certificate :=
  [⟨![3,5,14,15,30],[24,26,0,2,12,25,72,28,6,14,17,1],[240,472,212,204],82⟩,
   ⟨![3,5,14,15,31],[72,24,26,12,2,0,6,25,96,28,73,18],[2,228,220],112⟩,
   ⟨![3,5,14,22,25],[48,18,96,73,49,72,26,25,27,28,4,12],[78,120,196,236,148],16⟩]

private theorem c689_ok : c689.all check = true := by decide +kernel

private def c692 : List Certificate :=
  [⟨![3,5,14,22,26],[4,3,18,20,25,2,14,28,24,7,23,12],[95,32,78,52],16⟩,
   ⟨![3,5,14,22,31],[18,4,28,26,96,25,23,7,12,2,1,20],[2,120,132,220],106⟩,
   ⟨![3,5,14,23,24],[24,0,27,25,26,12,49,74,6,72,48,38],[112,94,220],132⟩,
   ⟨![3,5,14,23,27],[96,18,49,72,12,26,48,24,73,28,7,25],[60,90,110,0],86⟩]

private theorem c692_ok : c692.all check = true := by decide +kernel

def packet29 : List Verified :=
  [⟨c680, c680_ok⟩,
   ⟨c683, c683_ok⟩,
   ⟨c687, c687_ok⟩,
   ⟨c689, c689_ok⟩,
   ⟨c692, c692_ok⟩]

end Rota.Field5.Binary
