import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c491 : List Certificate :=
  [⟨![1,7,11,15,28],[48,26,32,33,30,56,54,78,86,59,35,72],[240,440,176],240⟩,
   ⟨![1,7,11,15,29],[48,26,30,78,72,56,86,54,35,33,57,59],[440,240,186],163⟩]

private theorem c491_ok : c491.all check = true := by decide +kernel

private def c493 : List Certificate :=
  [⟨![1,7,11,15,30],[48,26,72,78,86,59,32,54,56,33,30,57],[264,408,163],35⟩]

private theorem c493_ok : c493.all check = true := by decide +kernel

private def c494 : List Certificate :=
  [⟨![1,7,11,15,31],[26,48,72,86,117,107,111,78,30,93,56,57],[488,312,166,37],18⟩,
   ⟨![1,7,11,19,28],[49,28,72,87,31,83,62,58,36,86,102,34],[14,376,391,180,204],16⟩]

private theorem c494_ok : c494.all check = true := by decide +kernel

private def c496 : List Certificate :=
  [⟨![1,7,11,19,29],[28,72,49,102,110,117,62,87,58,31,36,83],[6,308,328,33,28],22⟩,
   ⟨![1,7,11,21,26],[33,57,72,26,96,51,49,42,27,87,56,107],[14,148,164,118],26⟩,
   ⟨![1,7,11,21,27],[33,96,57,107,51,72,49,26,42,110,102,31],[4,42],20⟩]

private theorem c496_ok : c496.all check = true := by decide +kernel

private def c499 : List Certificate :=
  [⟨![1,7,11,22,30],[49,28,26,96,42,51,52,58,31,57,55,32],[0,360,350],20⟩,
   ⟨![1,7,11,22,31],[26,28,49,96,42,102,107,110,31,34,51,52],[4,106,86],24⟩]

private theorem c499_ok : c499.all check = true := by decide +kernel

private def c501 : List Certificate :=
  [⟨![1,7,11,23,30],[49,28,26,72,96,56,32,42,78,31,33,87],[106,56],35⟩]

private theorem c501_ok : c501.all check = true := by decide +kernel

private def c502 : List Certificate :=
  [⟨![1,7,11,23,31],[96,28,26,49,72,102,117,110,107,93,87,31],[6,46,26],24⟩,
   ⟨![1,7,11,28,30],[26,48,49,28,31,53,57,29,30,55,52,27],[116,48,188],20⟩]

private theorem c502_ok : c502.all check = true := by decide +kernel

def packet18 : List Verified :=
  [⟨c491, c491_ok⟩,
   ⟨c493, c493_ok⟩,
   ⟨c494, c494_ok⟩,
   ⟨c496, c496_ok⟩,
   ⟨c499, c499_ok⟩,
   ⟨c501, c501_ok⟩,
   ⟨c502, c502_ok⟩]

end Rota.Field5.Binary
