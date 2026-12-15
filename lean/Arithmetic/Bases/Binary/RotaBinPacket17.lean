import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c477 : List Certificate :=
  [⟨![1,6,15,27,30],[48,72,49,54,55,83,80,73,58,59,81,78],[8,236,214],101⟩,
   ⟨![1,6,15,27,31],[49,48,72,96,104,54,55,83,102,80,58,81],[4,68,52],26⟩]

private theorem c477_ok : c477.all check = true := by decide +kernel

private def c479 : List Certificate :=
  [⟨![1,7,11,14,19],[48,26,30,56,32,111,78,36,47,54,117,86],[240,296,35,60],240⟩,
   ⟨![1,7,11,14,21],[48,30,54,36,26,72,24,86,56,35,111,62],[312,240,56,280,126],16⟩,
   ⟨![1,7,11,14,22],[48,24,54,30,36,26,53,50,72,56,28,62],[264,312,70,240],35⟩]

private theorem c479_ok : c479.all check = true := by decide +kernel

private def c482 : List Certificate :=
  [⟨![1,7,11,14,23],[48,30,54,72,26,111,36,24,107,117,69,56],[240,360],102⟩,
   ⟨![1,7,11,14,28],[26,48,29,35,30,56,51,24,53,57,33,50],[440,240],176⟩,
   ⟨![1,7,11,14,29],[26,48,30,35,56,57,32,54,59,33,36,53],[264,456],178⟩]

private theorem c482_ok : c482.all check = true := by decide +kernel

private def c485 : List Certificate :=
  [⟨![1,7,11,14,30],[48,26,27,24,53,50,30,59,56,33,35,54],[240,376,116,240],30⟩,
   ⟨![1,7,11,14,31],[48,26,30,56,35,57,111,107,72,24,50,117],[488,296,178,472],20⟩]

private theorem c485_ok : c485.all check = true := by decide +kernel

private def c487 : List Certificate :=
  [⟨![1,7,11,15,19],[26,48,86,93,78,36,30,62,56,117,54,32,47,107,69,111],[6,98,86,161],16⟩,
   ⟨![1,7,11,15,21],[30,48,78,54,72,86,36,83,26,56,32,111],[312,240,53,240,35],118⟩]

private theorem c487_ok : c487.all check = true := by decide +kernel

private def c489 : List Certificate :=
  [⟨![1,7,11,15,22],[48,72,30,54,78,26,36,86,83,93,62,77],[240,344,86],240⟩,
   ⟨![1,7,11,15,23],[72,30,26,78,111,36,54,86,117,93,83,107],[240,328,78],102⟩]

private theorem c489_ok : c489.all check = true := by decide +kernel

def packet17 : List Verified :=
  [⟨c477, c477_ok⟩,
   ⟨c479, c479_ok⟩,
   ⟨c482, c482_ok⟩,
   ⟨c485, c485_ok⟩,
   ⟨c487, c487_ok⟩,
   ⟨c489, c489_ok⟩]

end Rota.Field5.Binary
