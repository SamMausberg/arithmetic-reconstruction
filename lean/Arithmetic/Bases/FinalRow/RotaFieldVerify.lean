import Arithmetic.Bases.FinalRow.RotaFieldAtoms
import Arithmetic.Bases.FinalRow.RotaFieldFormDef

/-!
# Kernel verification of the two finite mixed forms

Both designs use the same first ordinary permutation. The lists below
are the 68 and 70 surviving signed terms, in determinant order. The
kernel reduces the generic sparse expansion to each literal list.
-/
open Matrix
namespace Rota.Field5.Expansion
def baseP : Word := ![1,0,3,2,4]
def splitQ : Word := ![0,1,2,4,3]
def cyclicQ : Word := ![0,2,1,4,3]

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def splitTerms : List Atom :=
  [⟨1,3,3,1,1⟩, ⟨-1,3,1,1,3⟩, ⟨-1,3,0,0,3⟩, ⟨-1,4,4,0,0⟩, ⟨-1,4,1,1,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨-1,3,1,1,3⟩, ⟨1,3,3,0,0⟩, ⟨-1,3,0,0,3⟩, ⟨-1,4,4,1,1⟩, ⟨-1,4,1,1,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨-1,3,3,1,1⟩, ⟨1,3,4,4,3⟩, ⟨1,3,1,1,3⟩, ⟨1,4,4,4,4⟩, ⟨1,4,1,1,4⟩,
   ⟨-1,3,3,0,0⟩, ⟨1,3,4,4,3⟩, ⟨1,3,0,0,3⟩, ⟨1,4,4,4,4⟩, ⟨1,4,0,0,4⟩,
   ⟨-1,2,1,1,2⟩, ⟨1,2,2,0,0⟩, ⟨-1,2,0,0,2⟩, ⟨-1,4,4,1,1⟩, ⟨-1,4,1,1,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨1,2,2,1,1⟩, ⟨-1,2,1,1,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,4,4,0,0⟩, ⟨-1,4,1,1,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,1,1,2⟩, ⟨-1,2,2,1,1⟩, ⟨1,4,4,4,4⟩, ⟨1,4,1,1,4⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,0,0,2⟩, ⟨-1,2,2,0,0⟩, ⟨1,4,4,4,4⟩, ⟨1,4,0,0,4⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,1,1,2⟩, ⟨1,2,2,1,1⟩, ⟨1,3,4,4,3⟩, ⟨1,3,1,1,3⟩, ⟨-1,3,3,4,4⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,2,0,0⟩, ⟨1,2,0,0,2⟩, ⟨1,3,4,4,3⟩, ⟨1,3,0,0,3⟩, ⟨-1,3,3,4,4⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,1,1,2⟩, ⟨-1,2,2,4,4⟩, ⟨1,3,4,4,3⟩, ⟨1,3,3,1,1⟩, ⟨1,3,1,1,3⟩,
   ⟨1,2,4,4,2⟩, ⟨1,2,0,0,2⟩, ⟨-1,2,2,4,4⟩, ⟨1,3,4,4,3⟩, ⟨1,3,3,0,0⟩, ⟨1,3,0,0,3⟩]

theorem split_checked : atoms baseP splitQ 0 2 = splitTerms := by
  decide +kernel

theorem split_form {K : Type*} [Field K] (A B : Mat K) :
    form baseP splitQ 0 2 A B = sForm A B := by
  rw [← atoms_sum, split_checked, sForm]
  simp only [splitTerms, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one]
  ring

def cyclicTerms : List Atom :=
  [⟨1,0,1,1,0⟩, ⟨1,0,0,0,0⟩, ⟨-1,2,2,1,1⟩, ⟨1,2,1,1,2⟩, ⟨1,2,0,0,2⟩, ⟨1,0,1,1,0⟩, ⟨1,0,0,0,0⟩, ⟨-1,2,2,1,1⟩, ⟨1,2,1,1,2⟩, ⟨1,2,0,0,2⟩,
   ⟨-1,0,0,3,3⟩, ⟨-1,2,2,3,3⟩, ⟨1,0,0,1,1⟩, ⟨1,2,2,1,1⟩,
   ⟨-1,2,2,3,3⟩, ⟨1,0,3,3,0⟩, ⟨1,0,0,0,0⟩, ⟨1,2,3,3,2⟩, ⟨1,2,0,0,2⟩,
   ⟨-1,4,4,1,1⟩, ⟨-1,2,1,1,2⟩, ⟨1,2,2,0,0⟩, ⟨-1,2,0,0,2⟩, ⟨-1,4,1,1,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨-1,0,3,3,0⟩, ⟨-1,0,1,1,0⟩, ⟨1,0,0,1,1⟩, ⟨-1,2,3,3,2⟩, ⟨-1,2,1,1,2⟩, ⟨-1,2,2,3,3⟩,
   ⟨-1,4,4,0,0⟩, ⟨1,4,4,3,3⟩, ⟨-1,2,2,0,0⟩, ⟨1,2,2,3,3⟩,
   ⟨1,4,4,1,1⟩, ⟨1,4,4,3,3⟩, ⟨-1,0,0,1,1⟩, ⟨-1,0,0,3,3⟩,
   ⟨1,4,4,3,3⟩, ⟨-1,0,3,3,0⟩, ⟨-1,0,0,0,0⟩, ⟨-1,4,3,3,4⟩, ⟨-1,4,0,0,4⟩,
   ⟨-1,4,4,1,1⟩, ⟨-1,4,4,0,0⟩, ⟨1,2,2,1,1⟩, ⟨1,2,2,0,0⟩,
   ⟨-1,4,4,1,1⟩, ⟨1,0,1,1,0⟩, ⟨1,0,0,0,0⟩, ⟨1,4,1,1,4⟩, ⟨1,4,0,0,4⟩,
   ⟨-1,4,4,0,0⟩, ⟨-1,2,3,3,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,4,3,3,4⟩, ⟨-1,4,0,0,4⟩, ⟨1,2,2,3,3⟩,
   ⟨1,4,4,1,1⟩, ⟨-1,0,3,3,0⟩, ⟨-1,0,1,1,0⟩, ⟨-1,4,3,3,4⟩, ⟨-1,4,1,1,4⟩, ⟨-1,0,0,3,3⟩,
   ⟨-1,0,3,3,0⟩, ⟨-1,0,0,0,0⟩, ⟨-1,4,3,3,4⟩, ⟨-1,4,0,0,4⟩, ⟨1,4,4,3,3⟩]

theorem cyclic_checked : atoms baseP cyclicQ 2 3 = cyclicTerms := by
  decide +kernel

theorem cyclic_form {K : Type*} [Field K] (A B : Mat K) :
    form baseP cyclicQ 2 3 A B = tForm A B := by
  rw [← atoms_sum, cyclic_checked, tForm]
  simp only [cyclicTerms, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one]
  ring


end Rota.Field5.Expansion
