import Arithmetic.Bases.Exceptional.RotaBlockRanks
import Arithmetic.Bases.FinalRow.RotaFour

/-!
# Three exceptional bases over every field, in every dimension

The first n−3 matrices may be different presentations of the same
projective frame. Columns are the vectors of each input basis. The
output permutations order the labels of each input, and linear
independence is asserted for the assembled n vectors of each column.
-/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

variable {n : ℕ}

theorem rank_four : Universal 4 K :=
  rank_four_of (fun _ _ hx hy => Field4.universal_prefix (by simp) hx hy)

/-- The ordinary Rota statement with three exceptional rows. -/
theorem three_exceptional (hn : 3 ≤ n)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X : Fin 3 → Sq (Fin n) K) (hx : ∀ a, (X a).det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (p : Fin 3 → Equiv.Perm (Fin n)),
      Layout U X w p :=
  (all_of_four rank_four hn).arrange hn E he U hu X hx

/-- In dimensions generated additively by four and five we may arrange
all the other rows before the last basis is supplied. -/
theorem last_unknown (hn : covered n)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X Y : Sq (Fin n) K) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (s t : Equiv.Perm (Fin n)),
      ∀ Z : Sq (Fin n) K, Z.det ≠ 0 → ∃ u : Equiv.Perm (Fin n),
        Layout U ![X,Y,Z] w ![s,t,u] :=
  (large_of_four rank_four hn).arrange (by unfold covered at hn; omega) E he U hu X Y hx hy

end Rota.Block
