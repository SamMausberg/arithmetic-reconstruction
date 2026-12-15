import Arithmetic.Bases.Binary.RotaBinRun

/-! A collection of independently checked binary certificates. -/
namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 150000

private def c353 : List Certificate :=
  [⟨![1,3,13,23,31],[102,83,78,81,80,104,105,28,107,56,55,57,26,25,24,42,41,39,38,36],[0,56],70⟩,
   ⟨![1,3,14,22,28],[25,26,24,42,39,41,33,32,38,34,36,56],[0,196,184],48⟩,
   ⟨![1,3,14,22,29],[28,25,26,24,42,57,58,55,83,80,56,102,81,38,31,41],[0,202],180⟩]

private theorem c353_ok : c353.all check = true := by decide +kernel

private def c356 : List Certificate :=
  [⟨![1,3,14,22,30],[28,26,27,42,31,36,39,38,33,34,32,41],[0,46,192],180⟩,
   ⟨![1,3,14,22,31],[28,25,26,42,27,102,44,32,39,38,41,31],[0,36,90],70⟩,
   ⟨![1,3,14,23,28],[26,25,28,24,39,38,83,56,58,80,78,57],[0,174,148],16⟩]

private theorem c356_ok : c356.all check = true := by decide +kernel

private def c359 : List Certificate :=
  [⟨![1,3,14,23,29],[28,25,26,57,102,78,58,80,55,83,81,56,24,107,104,39,36,41,38,32],[0,184],197⟩,
   ⟨![1,3,14,23,30],[28,25,26,24,102,38,42,36,41,39,32,57],[0,212,234],176⟩]

private theorem c359_ok : c359.all check = true := by decide +kernel

private def c361 : List Certificate :=
  [⟨![1,3,14,23,31],[28,25,26,102,24,78,57,58,42,56,81,83,104,107,36,38,39,41,44,32],[0,202],180⟩,
   ⟨![1,3,15,23,28],[25,26,78,83,80,81,58,56,55,102,57,24,104,107,36,38,41,31,39,32],[4,110],80⟩]

private theorem c361_ok : c361.all check = true := by decide +kernel

private def c363 : List Certificate :=
  [⟨![1,3,15,23,29],[83,56,102,58,57,80,55,81,28,25,107,104,27,105,31,32],[0,296,282],94⟩]

private theorem c363_ok : c363.all check = true := by decide +kernel

private def c364 : List Certificate :=
  [⟨![1,3,15,23,30],[28,102,26,25,27,56,55,78,83,81,58,80,57,107,104,34,32,36,39,42],[4,308,329],18⟩]

private theorem c364_ok : c364.all check = true := by decide +kernel

private def c365 : List Certificate :=
  [⟨![1,3,15,23,31],[102,28,25,57,56,81,83,55,80,58,107,104,27,106,42,33,39,38,36,32],[6,218],225⟩,
   ⟨![1,6,10,14,18],[48,26,117,24,50,62,93,36,96,69,47,54,32,111,30,107],[0,32,18],52⟩,
   ⟨![1,6,10,14,19],[117,72,96,107,111,26,93,97,48,109,102,110],[0,32,18],52⟩]

private theorem c365_ok : c365.all check = true := by decide +kernel

def packet12 : List Verified :=
  [⟨c353, c353_ok⟩,
   ⟨c356, c356_ok⟩,
   ⟨c359, c359_ok⟩,
   ⟨c361, c361_ok⟩,
   ⟨c363, c363_ok⟩,
   ⟨c364, c364_ok⟩,
   ⟨c365, c365_ok⟩]

end Rota.Field5.Binary
