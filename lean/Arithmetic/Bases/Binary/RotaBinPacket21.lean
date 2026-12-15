import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c527 : List Certificate :=
  [⟨![1,14,22,26,31],[100,96,98,110,105,24,49,76,74,73,25,104],[372,410,18],52⟩]

private theorem c527_ok : c527.all check = true := by decide +kernel

private def c528 : List Certificate :=
  [⟨![1,14,22,27,29],[76,73,74,87,80,72,24,114,49,100,86,82],[406,368,26],39⟩,
   ⟨![1,14,22,27,30],[76,73,72,90,89,87,80,82,24,79,81,49],[0,384],370⟩]

private theorem c528_ok : c528.all check = true := by decide +kernel

private def c530 : List Certificate :=
  [⟨![1,14,22,27,31],[76,74,73,100,90,114,105,110,75,98,24,97],[140,156,35],50⟩]

private theorem c530_ok : c530.all check = true := by decide +kernel

private def c531 : List Certificate :=
  [⟨![1,14,23,27,29],[49,76,73,48,74,52,87,65,82,80,55,24],[358,326,18],24⟩]

private theorem c531_ok : c531.all check = true := by decide +kernel

private def c532 : List Certificate :=
  [⟨![1,14,23,27,30],[49,76,52,48,73,74,72,50,87,82,63,55],[342,404,188],24⟩]

private theorem c532_ok : c532.all check = true := by decide +kernel

private def c533 : List Certificate :=
  [⟨![1,14,23,27,31],[76,49,52,74,48,73,110,114,24,105,72,50],[478,342,120],180⟩]

private theorem c533_ok : c533.all check = true := by decide +kernel

private def c534 : List Certificate :=
  [⟨![1,15,23,27,29],[76,24,49,74,29,25,48,52,73,82,54,55],[308,348,24],37⟩]

private theorem c534_ok : c534.all check = true := by decide +kernel

def packet21 : List Verified :=
  [⟨c527, c527_ok⟩,
   ⟨c528, c528_ok⟩,
   ⟨c530, c530_ok⟩,
   ⟨c531, c531_ok⟩,
   ⟨c532, c532_ok⟩,
   ⟨c533, c533_ok⟩,
   ⟨c534, c534_ok⟩]

end Rota.Field5.Binary
