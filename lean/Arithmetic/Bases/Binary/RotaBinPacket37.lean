import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c796 : List Certificate :=
  [⟨![3,7,15,25,27],[25,48,49,24,1,0,6,7,96,72,28,97],[98,60,35],16⟩,
   ⟨![3,7,15,25,28],[24,28,25,49,0,29,4,48,1,5,52,53],[376,180,316],122⟩]

private theorem c796_ok : c796.all check = true := by decide +kernel

private def c798 : List Certificate :=
  [⟨![3,7,15,25,31],[25,1,28,24,48,49,96,4,0,29,7,6],[220,240,478],35⟩]

private theorem c798_ok : c798.all check = true := by decide +kernel

private def c799 : List Certificate :=
  [⟨![3,7,15,27,29],[25,24,28,1,49,72,48,0,4,26,7,6],[408,364,196],296⟩]

private theorem c799_ok : c799.all check = true := by decide +kernel

private def c800 : List Certificate :=
  [⟨![3,7,15,28,29],[28,24,26,25,4,1,2,0,49,48,51,53],[456,488,16,50],24⟩]

private theorem c800_ok : c800.all check = true := by decide +kernel

private def c801 : List Certificate :=
  [⟨![3,7,15,29,31],[25,28,26,24,0,1,2,4,49,48,96,72],[102,78,392],16⟩]

private theorem c801_ok : c801.all check = true := by decide +kernel

private def c802 : List Certificate :=
  [⟨![3,12,21,23,29],[76,16,72,52,74,100,13,50,48,14,49,98],[312,132,462],265⟩,
   ⟨![3,12,21,23,30],[76,16,52,100,14,22,74,12,73,10,13,72],[12,452,444,112],24⟩,
   ⟨![3,12,21,23,31],[76,16,100,52,22,98,74,73,72,48,13,10],[56,252,312],74⟩]

private theorem c802_ok : c802.all check = true := by decide +kernel

private def c805 : List Certificate :=
  [⟨![3,12,21,27,30],[76,16,100,49,72,7,14,74,12,22,13,73],[410,376,60],432⟩,
   ⟨![3,12,21,27,31],[76,100,16,49,22,96,73,72,74,7,14,13],[120,148,176],56⟩]

private theorem c805_ok : c805.all check = true := by decide +kernel

def packet37 : List Verified :=
  [⟨c796, c796_ok⟩,
   ⟨c798, c798_ok⟩,
   ⟨c799, c799_ok⟩,
   ⟨c800, c800_ok⟩,
   ⟨c801, c801_ok⟩,
   ⟨c802, c802_ok⟩,
   ⟨c805, c805_ok⟩]

end Rota.Field5.Binary
