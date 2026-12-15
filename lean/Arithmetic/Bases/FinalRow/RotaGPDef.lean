import Arithmetic.Bases.FinalRow.RotaFieldDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-- Four row colors. -/
abbrev Row := Fin 4
abbrev Cub := Row → Bool
abbrev Tri := Row → Fin 3

def opp (s : Cub) : Cub := fun i ↦ !(s i)
def vertex (i : Row) : Cub := fun j ↦ decide (i = j)
def pair (i j : Row) : Cub := fun k ↦ decide (i = k ∨ j = k)

/-- Internal general position of a rectangular block of labels. -/
def General {β : Type*} (m : Row → β → Vec K) : Prop :=
  ∀ (u : Idx → Row × β), Function.Injective u →
    LinearIndependent K (fun i ↦ m (u i).1 (u i).2)

/-- A column normal, in coordinates of the standard basis. -/
def normal (X : Row → Vec K) : Vec K :=
  fun j ↦ box (X 0) (X 1) (X 2) (X 3) (coord j)

def normals {β : Type*} (m : Row → β → Vec K) (u : Row → β) : Vec K :=
  normal (fun i ↦ m i (u i))

/-- The functional vanishes exactly on the selected labels. -/
def Pattern {β : Type*} (m : Row → β → Vec K) (F : (Row → β) → Vec K) : Prop :=
  ∀ s i b, F s ⬝ᵥ m i b = 0 ↔ s i = b

/-- Edge coordinate of the wedge of normals from complementary columns. -/
def edge (F : Cub → Vec K) (u v : Vec K) : Cub → K :=
  fun s ↦ F s ⬝ᵥ u * (F (opp s) ⬝ᵥ v) - F s ⬝ᵥ v * (F (opp s) ⬝ᵥ u)

/-- Span of the edge coordinates after projecting from a given covector. -/
def edges (F : Cub → Vec K) (w : Vec K) : Submodule K (Cub → K) :=
  span K {p | ∃ u v, w ⬝ᵥ u = 0 ∧ w ⬝ᵥ v = 0 ∧ p = edge F u v}

def pairFlat (m : Row → Bool → Vec K) (i : Row) : Submodule K (Vec K) :=
  span K {m i false, m i true}

/-- A transversal line to the four pairs in projective four-space. -/
def HasLine (m : Row → Bool → Vec K) : Prop :=
  ∃ E : Submodule K (Vec K), finrank K E = 2 ∧
    ∀ i, ¬ Disjoint E (pairFlat m i)

/-- Some ordering of the two unchosen labels in each row. -/
def rest (b : Fin 3) (e : Bool) : Fin 3 := b + if e then 2 else 1

def residual (m : Row → Fin 3 → Vec K) (t : Tri) (i : Row) (e : Bool) : Vec K :=
  m i (rest (t i) e)

lemma rest_inj : ∀ i, Function.Injective (rest i) := by decide +kernel
lemma rest_ne : ∀ i e, i ≠ rest i e := by decide +kernel

end Rota.Field5.GP
