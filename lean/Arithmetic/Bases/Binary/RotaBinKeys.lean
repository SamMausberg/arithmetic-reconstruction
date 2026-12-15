import Arithmetic.Bases.Binary.RotaBinPack
import Arithmetic.Bases.FinalRow.RotaFieldPermList

/-!
# Canonical binary bases

Each column is represented by a five-bit integer. A weight is the sum of
the five one-hot words with the smallest masks given most significance.
There are 120 weights to compare for each basis. We pack all permutations
of a column together and sum the five packed words at once.
-/
namespace Rota.Field5.Binary
namespace Orbit

def encode (f : Idx → Bool) : ℕ :=
  (f 0).toNat + 2*((f 1).toNat + 2*((f 2).toNat + 2*((f 3).toNat + 2*(f 4).toNat)))

def convert (p : Idx → Idx) (x : ℕ) : ℕ := encode (fun i ↦ x.testBit (p i).val)

def spot (x : ℕ) : ℕ := 1 <<< (31-x)

def key (z : Idx → ℕ) : ℕ := spot (z 0) + spot (z 1) + spot (z 2) + spot (z 3) + spot (z 4)

def weights (z : Idx → ℕ) (p : Idx → Idx) : ℕ := key (convert p ∘ z)

def packed (x : ℕ) : ℕ := pack 35 permList (fun p ↦ spot (convert p x))

def cache : List ℕ :=
  [packed 0,packed 1,packed 2,packed 3,packed 4,packed 5,packed 6,packed 7,
   packed 8,packed 9,packed 10,packed 11,packed 12,packed 13,packed 14,packed 15,
   packed 16,packed 17,packed 18,packed 19,packed 20,packed 21,packed 22,packed 23,
   packed 24,packed 25,packed 26,packed 27,packed 28,packed 29,packed 30,packed 31]

def use (x : ℕ) : ℕ := cache[x]?.getD 0

def allKeys (z : Idx → ℕ) : ℕ :=
  use (z 0) + use (z 1) + use (z 2) + use (z 3) + use (z 4)

def total : ℕ := pack 35 permList (fun _ ↦ 1)

def num (z : Idx → ℕ) (k : ℕ) : ℕ := pack_ge 35 (allKeys z) total k

def good (z : Idx → ℕ) : Bool :=
  z 0 < 32 && z 1 < 32 && z 2 < 32 && z 3 < 32 && z 4 < 32 && num z (key z+1) == 0

def size (z : Idx → ℕ) : ℕ := 14400 / num z (key z)

set_option maxRecDepth 40000
set_option maxHeartbeats 100000000
theorem reps_good : reps.all good = true := by decide +kernel
theorem reps_size : (reps.map size).sum = 9999360 := by decide +kernel

end Orbit
end Rota.Field5.Binary
