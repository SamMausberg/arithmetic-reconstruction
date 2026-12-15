import Arithmetic.Bases.FinalRow.RotaFieldMix

/-! The two mixed forms from the split and cyclic choices of columns. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

def sForm (A B : Mat K) : K :=
    A 3 3 * B 1 1
    + A 3 1 * B 1 3
    + A 3 0 * B 0 3
    - 2 * A 4 4 * B 0 0
    - 2 * A 4 1 * B 1 4
    - 2 * A 4 0 * B 0 4
    + A 3 3 * B 0 0
    - 2 * A 4 4 * B 1 1
    + 6 * A 3 4 * B 4 3
    + 4 * A 4 4 * B 4 4
    + A 2 1 * B 1 2
    + A 2 2 * B 0 0
    + A 2 0 * B 0 2
    + A 2 2 * B 1 1
    + 6 * A 2 4 * B 4 2
    - 2 * A 3 3 * B 4 4
    - 2 * A 2 2 * B 4 4

def tForm (A B : Mat K) : K :=
    A 0 1 * B 1 0
    + 2 * A 0 0 * B 0 0
    + A 2 0 * B 0 2
    - 3 * A 0 0 * B 3 3
    - A 2 2 * B 3 3
    + A 0 0 * B 1 1
    - 3 * A 0 3 * B 3 0
    - A 2 3 * B 3 2
    - A 4 4 * B 1 1
    + A 2 2 * B 0 0
    - A 4 1 * B 1 4
    - 3 * A 4 0 * B 0 4
    - 3 * A 4 4 * B 0 0
    + 4 * A 4 4 * B 3 3
    - 4 * A 4 3 * B 3 4

end Rota.Field5
