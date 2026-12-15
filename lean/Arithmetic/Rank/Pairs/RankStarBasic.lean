import Arithmetic.Rank.Comparisons.RankModRelative
import Arithmetic.Rank.Comparisons.RankHomSelect
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
Five equally sized subspaces. The first two are coordinate axes,
the third is the diagonal, and the final two are graphs. In the
five-arrow pencil we use five source slots and only two target slots.
-/
namespace RankStar
open RankLoop
open scoped Matrix
abbrev Arrangement (D K : Type) := Fin 5 → Matrix (D ⊕ D) D K
variable {R K D U V Y Z : Type}

def frame [Zero R] [One R] [DecidableEq D] (M : Pair D R) : Arrangement D R :=
  ![Matrix.fromRows 1 0, Matrix.fromRows 0 1, Matrix.fromRows 1 1,
    Matrix.fromRows 1 (M 0), Matrix.fromRows 1 (M 1)]

def bundle [Zero R] (A : Fin 5 → Matrix V U R) :
    Fin 5 → Matrix V (Fin 5 × U) R := fun i =>
  Matrix.of fun a b => if b.1 = i then A i a b.2 else 0

def row (x : Fin 5 × D) : Option (D ⊕ D) :=
  if x.1 = 0 then some (.inl x.2) else if x.1 = 1 then some (.inr x.2) else none

def pad [Zero R] (A : Arrangement D R) : Fin 5 → Matrix (Fin 5 × D) (Fin 5 × D) R :=
  fun i => Matrix.of fun u v => (row u).elim 0 fun r => bundle A i r v

def square [Zero R] [One R] [DecidableEq D] (M : Pair D R) := pad (frame M)

def probes [Ring R] [DecidableEq D] (X : Pair D R) : Arrangement D R :=
  ![Matrix.fromRows 0 1, Matrix.fromRows 1 0, Matrix.fromRows (-1) 1,
    Matrix.fromRows (-(X 0)ᵀ) 1, Matrix.fromRows (-(X 1)ᵀ) 1]

/-- Every pair of labeled subspaces is a direct decomposition of the ambient space. -/
def Complementary [Field K] [Fintype D] [DecidableEq D] (A : Arrangement D K) : Prop :=
  ∀ i j, i ≠ j → IsUnit (Matrix.fromCols (A i) (A j))

noncomputable section
variable [Field K]

def d [Fintype U] [Fintype Z]
    (A : Fin 5 → Matrix V U K) (B : Fin 5 → Matrix Y Z K) :=
  (RankHom.pencil (bundle A) B).rank

def Dominates [Fintype D] (A B : Arrangement D K) : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (T : Arrangement Y K), Complementary T →
    d B T ≤ d A T

theorem pencil_apply (A : Fin 5 → Matrix V U K) (B : Fin 5 → Matrix Y Z K)
    (v : V) (y : Y) (i : Fin 5) (u : U) (z : Z) :
    RankHom.pencil (bundle A) B (v,y) ((i,u),z) = A i v u * B i y z := by
  simp [RankHom.pencil,bundle]

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem pad_rank [Fintype Y] [Fintype Z] (A : Arrangement D K) (B : Fin 5 → Matrix Y Z K) :
    (RankHom.pencil (pad A) B).rank = d A B := by
  let f : (Fin 5 × D) × Y → Option ((D ⊕ D) × Y) := fun p =>
    (row p.1).map (fun u => (u,p.2))
  let g : (D ⊕ D) × Y → (Fin 5 × D) × Y :=
    fun p => (Sum.elim (fun a => (0,a)) (fun a => (1,a)) p.1,p.2)
  have h : RankHom.pencil (pad A) B =
      RankLinear.cut (RankHom.pencil (bundle A) B) f some := by
    ext ⟨v,y⟩ ⟨u,z⟩
    cases hv : row v <;> simp [RankHom.pencil,pad,RankLinear.cut,f,hv]
  rw [h]
  exact RankLinear.cut_exact _ _ _ g id (by rintro ⟨a|b,y⟩ <;> rfl) (fun _ => rfl)

end
end RankStar
