import Arithmetic.Bases.FinalRow.RotaFieldAlternate

/-!
# Sparse integer terms in the mixed projector form

Each ordered pair of five-letter words gives at most one nonzero term.
The two completed words record the four indices of the projector entries.
-/
open Matrix Finset

namespace Rota.Field5.Expansion

structure Atom where
  factor : ℤ
  i : Idx
  j : Idx
  k : Idx
  l : Idx
  deriving DecidableEq, Repr

def missingSign (s : Idx) (w : Word) (j : Idx) : ℤ :=
  wordSign (Function.update w s j)

def missing (s : Idx) (w : Word) : List Idx :=
  letters.filter (fun j ↦ decide (missingSign s w j ≠ 0))

def atom (p q h : Word) (s t : Idx) (w : Choices) (j l : Idx) : Atom :=
  ⟨coef p q h w * missingSign s (fstWord w) j * missingSign t (sndWord w) l,
    fstWord w s, j, sndWord w t, l⟩

def atomsAt (p q h : Word) (s t : Idx) (w : Choices) : List Atom :=
  (missing s (fstWord w)).flatMap fun j ↦
    (missing t (sndWord w)).map fun l ↦ atom p q h s t w j l

def atomsFor (p q h : Word) (s t : Idx) : List Atom :=
  (assignments p q h).flatMap (atomsAt p q h s t)

def atoms (p q : Word) (s t : Idx) : List Atom :=
  (admissible p q).flatMap (fun h ↦ atomsFor p q h s t)

variable {K : Type*} [Field K]

def Atom.value (A B : Mat K) (u : Atom) := (u.factor : K) * A u.i u.j * B u.k u.l

theorem rowProj_sparse (A : Mat K) (s : Idx) (w : Word) :
    (rowProj A s w).det = sumL (missing s w) (fun j ↦ (missingSign s w j : K) * A (w s) j) := by
  rw [missing, sumL_filter, sumL_letters, rowProj_det]
  · rfl
  intro j hj
  have he : missingSign s w j = 0 := by simpa using hj
  rw [he, Int.cast_zero, zero_mul]

theorem atom_sum (p q h : Word) (s t : Idx) (w : Choices) (A B : Mat K) :
    sumL (atomsAt p q h s t w) (Atom.value A B) = contribution p q h s t w A B := by
  rw [contribution, rowProj_sparse, rowProj_sparse, atomsAt, sumL_flat,
    ← sumL_mul_left (missing s (fstWord w)),
    ← sumL_mul_right]
  apply sumL_congr
  intro j
  rw [sumL_map, ← sumL_mul_left]
  apply sumL_congr
  intro l
  simp only [Atom.value, atom, Int.cast_mul]
  ring

theorem atoms_sum (p q : Word) (s t : Idx) (A B : Mat K) :
    sumL (atoms p q s t) (Atom.value A B) = form p q s t A B := by
  simp only [atoms, atomsFor, sumL_flat, atom_sum, form]

end Rota.Field5.Expansion
