import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A universal four-row prefix at rank five

Matrices list their basis vectors as columns. In a trial arrangement the
i-th row of the trial matrix is the linear form defined by the four labels
placed in column i, evaluated on the five standard coordinate vectors.
-/
open Matrix
open scoped Classical

noncomputable section
namespace Rota.Field5

abbrev Idx := Fin 5
abbrev Mat (K : Type*) := Matrix Idx Idx K
abbrev Vec (K : Type*) := Idx → K
abbrev Perm := Equiv.Perm Idx

variable {K : Type*} [Field K]

def coord (j : Idx) : Vec K := fun i ↦ if i = j then 1 else 0

def column (X : Mat K) (j : Idx) : Vec K := fun i ↦ X i j

def box (a b c d e : Vec K) : K :=
  Matrix.det (Matrix.of ![a, b, c, d, e])

def trial (U V X Y : Mat K) (p q s t : Perm) : Mat K :=
  Matrix.of (fun i j ↦ box (column U (p i)) (column V (q i)) (column X (s i))
    (column Y (t i)) (coord j))

def Prefix (U V X Y : Mat K) : Prop :=
  ∃ p q s t : Perm, (trial U V X Y p q s t).det ≠ 0

def Full (X : Mat K) : Prop := ∀ i j, X i j ≠ 0

theorem column_one (j : Idx) : column (1 : Mat K) j = coord j := by
  funext i
  simp [column, coord, Matrix.one_apply]

end Rota.Field5
