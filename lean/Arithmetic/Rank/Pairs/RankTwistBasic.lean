import Arithmetic.Arrangements.Orbits.CommuteTheorem
import Arithmetic.Rank.Pairs.RankStarBasic
import Arithmetic.Rank.Operators.RankRatioTensor

/-!
Two invertible slopes. The fixed matrices are R, R² for the companion
of x³-x-1. The second diagonal contains ones, but the perturbation
has zero diagonal so that all final entries stay binary.
-/
noncomputable section
namespace RankTwist
open RankLoop Orbit.Radical
open scoped Matrix Kronecker

abbrev Space (U V : Type) := Fin 3 × Layer U V
abbrev Tripled (U V : Type) := (Fin 5 × Space U V) × Fin 5
variable {U V D R K : Type}

def root (R : Type) [Zero R] [One R] : Pair (Fin 3) R :=
  ![!![0,0,1;1,0,1;0,1,0], !![0,1,0;0,1,1;1,0,1]]

def twist [Semiring R] [DecidableEq D] (M : Pair D R) : Pair (Fin 3 × D) R :=
  fun i => root R i ⊗ₖ (1 : Matrix D D R) + (1 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ M i

variable [DecidableEq U] [DecidableEq V]

def build [Semiring R] (A : Fin 3 → Matrix V U R) : Pair (Space U V) R :=
  twist (encode A)

def output [Semiring R] (A : Fin 3 → Matrix V U R) :
    Fin 3 → Matrix (Tripled U V) (Tripled U V) R :=
  RankHom.Three.lift (m := 4) (RankStar.square (build A))

theorem cast [Field K] (A : Fin 3 → Matrix V U ℤ) :
    RankHom.cast K (build A) = build (RankHom.cast K A) := by
  unfold build
  rw [←Orbit.Radical.cast]
  funext i
  ext ⟨l,v⟩ ⟨j,u⟩
  simp only [RankHom.cast,twist,Matrix.map_apply,Matrix.add_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> simp [root]

theorem binary (n : ℕ) (S : RankHom.Support) : Orbit.Binary (build (RankHom.decode n S)) := by
  rintro i ⟨l,v⟩ ⟨j,u⟩
  let A := RankHom.decode n S
  have hb : root ℤ i l j = 0 ∨ root ℤ i l j = 1 := by
    fin_cases i <;> fin_cases l <;> fin_cases j <;> simp [root]
  have hc : encode A i v v = 0 := by
    rcases v with ⟨a,t⟩|w
    · by_cases h : a = 0
      · simp [encode,h,Ne.symm (Fin.succ_ne_zero i)]
      · simp [encode,h]
    · rfl
  change twist (encode A) i (l,v) (j,u) = _ ∨ twist (encode A) i (l,v) (j,u) = _
  by_cases hv : v = u
  · subst u
    simpa [twist,hc] using hb
  · by_cases hl : l = j
    · subst j
      simpa [twist,hv,A] using Orbit.Radical.binary n S i v u
    · simp [twist,hv,hl]

end RankTwist
