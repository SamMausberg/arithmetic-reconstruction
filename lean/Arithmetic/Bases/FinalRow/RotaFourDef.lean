import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A universal three-row prefix at rank four

Matrices list their basis vectors as columns. In a trial arrangement the
i-th row of the trial matrix is the linear form defined by the three labels
placed in column i, evaluated on the four standard coordinate vectors.
-/
open Matrix
open scoped Classical

noncomputable section
namespace Rota.Field4

abbrev Idx := Fin 4
abbrev Mat (K : Type*) := Matrix Idx Idx K
abbrev Vec (K : Type*) := Idx → K
abbrev Perm := Equiv.Perm Idx

variable {K : Type*} [Field K]

def coord (j : Idx) : Vec K := fun i ↦ if i = j then 1 else 0

def column (X : Mat K) (j : Idx) : Vec K := fun i ↦ X i j

def box (a b c d : Vec K) : K :=
  Matrix.det (Matrix.of ![a, b, c, d])

def trial (E X Y : Mat K) (p s t : Perm) : Mat K :=
  Matrix.of (fun i j ↦ box (column E (p i)) (column X (s i))
    (column Y (t i)) (coord j))

def Prefix (E X Y : Mat K) : Prop :=
  ∃ p s t : Perm, (trial E X Y p s t).det ≠ 0

def Arranged (E X Y Z : Mat K) : Prop :=
  ∃ p s t u : Perm, ∀ i, box (column E (p i)) (column X (s i))
    (column Y (t i)) (column Z (u i)) ≠ 0

theorem column_one (j : Idx) : column (1 : Mat K) j = coord j := by
  funext i
  simp [column, coord, Matrix.one_apply]

end Rota.Field4
