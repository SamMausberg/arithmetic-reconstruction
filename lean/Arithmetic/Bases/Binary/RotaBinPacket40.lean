import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c828 : List Certificate :=
  [⟨![3,13,21,28,29],[48,49,76,29,97,52,27,24,1,5,0,10],[12,444,462,372,392,176],264⟩,
   ⟨![3,13,21,28,30],[100,97,50,49,52,24,27,29,48,25,19,22],[462,202,248],24⟩]

private theorem c828_ok : c828.all check = true := by decide +kernel

private def c830 : List Certificate :=
  [⟨![3,13,21,29,31],[100,98,76,25,48,29,99,50,27,52,24,49],[462,444,481,16],18⟩]

private theorem c830_ok : c830.all check = true := by decide +kernel

private def c831 : List Certificate :=
  [⟨![3,13,21,30,31],[100,97,98,50,48,49,29,52,24,74,73,25],[478,452,442,30],16⟩,
   ⟨![3,13,22,28,29],[49,52,48,8,7,24,6,10,29,25,27,97],[308,124,444],481⟩]

private theorem c831_ok : c831.all check = true := by decide +kernel

private def c833 : List Certificate :=
  [⟨![3,13,22,29,31],[100,98,52,50,49,76,48,97,24,29,27,25],[184,52,112],86⟩]

private theorem c833_ok : c833.all check = true := by decide +kernel

private def c834 : List Certificate :=
  [⟨![3,13,23,27,28],[76,52,48,74,73,49,50,72,6,14,10,13],[270,302,86],16⟩]

private theorem c834_ok : c834.all check = true := by decide +kernel

private def c835 : List Certificate :=
  [⟨![3,13,23,27,29],[76,49,52,73,48,74,72,50,24,7,25,29],[184,252,442],194⟩]

private theorem c835_ok : c835.all check = true := by decide +kernel

private def c836 : List Certificate :=
  [⟨![3,13,23,27,30],[76,49,7,16,74,73,48,52,6,13,14,10],[342,188,402],176⟩]

private theorem c836_ok : c836.all check = true := by decide +kernel

def packet40 : List Verified :=
  [⟨c828, c828_ok⟩,
   ⟨c830, c830_ok⟩,
   ⟨c831, c831_ok⟩,
   ⟨c833, c833_ok⟩,
   ⟨c834, c834_ok⟩,
   ⟨c835, c835_ok⟩,
   ⟨c836, c836_ok⟩]

end Rota.Field5.Binary
