import Arithmetic.Bases.FinalRow.RotaFourMarked

/-!
# The four coefficient identities

The fixed slot s excludes its own coordinate from both indices of the
mixed form. Each surviving off-diagonal position has coefficient 4.
-/
namespace Rota.Field4

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {K : Type*} [Field K]

private theorem atoms_0 : atoms 0 =
  [⟨-1,2,3,3,2⟩, ⟨-1,2,3,3,2⟩, ⟨1,2,2,3,3⟩, ⟨1,2,2,3,3⟩, ⟨1,3,3,2,2⟩, ⟨1,3,3,2,2⟩,
   ⟨-1,3,2,2,3⟩, ⟨-1,3,2,2,3⟩, ⟨-1,2,3,3,2⟩, ⟨1,2,2,3,3⟩, ⟨1,3,3,2,2⟩, ⟨-1,3,2,2,3⟩,
   ⟨1,2,2,3,3⟩, ⟨-1,2,3,3,2⟩, ⟨-1,3,2,2,3⟩, ⟨1,3,3,2,2⟩, ⟨-1,1,3,3,1⟩, ⟨1,1,1,3,3⟩,
   ⟨1,3,3,1,1⟩, ⟨-1,3,1,1,3⟩, ⟨-1,1,3,3,1⟩, ⟨1,1,1,3,3⟩, ⟨-1,1,3,3,1⟩, ⟨1,1,1,3,3⟩,
   ⟨1,3,3,1,1⟩, ⟨-1,3,1,1,3⟩, ⟨1,3,3,1,1⟩, ⟨-1,3,1,1,3⟩, ⟨1,1,1,3,3⟩, ⟨-1,1,3,3,1⟩,
   ⟨-1,3,1,1,3⟩, ⟨1,3,3,1,1⟩, ⟨1,1,1,2,2⟩, ⟨-1,1,2,2,1⟩, ⟨-1,2,1,1,2⟩, ⟨1,2,2,1,1⟩,
   ⟨1,1,1,2,2⟩, ⟨-1,1,2,2,1⟩, ⟨-1,2,1,1,2⟩, ⟨1,2,2,1,1⟩, ⟨-1,1,2,2,1⟩, ⟨1,1,1,2,2⟩,
   ⟨-1,1,2,2,1⟩, ⟨1,1,1,2,2⟩, ⟨1,2,2,1,1⟩, ⟨-1,2,1,1,2⟩, ⟨1,2,2,1,1⟩, ⟨-1,2,1,1,2⟩] := by
  decide +kernel

private theorem slot_0 (A B : Mat K) :
    sumL (atoms 0) (Atom.value A B) = 4 * mixed A B 0 := by
  simp only [atoms_0, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one, mixed,
    omitSlot, Fin.sum_univ_four]
  ring

private theorem atoms_1 : atoms 1 =
  [⟨-1,2,3,3,2⟩, ⟨-1,2,3,3,2⟩, ⟨1,3,3,2,2⟩, ⟨1,3,3,2,2⟩, ⟨1,2,2,3,3⟩, ⟨1,2,2,3,3⟩,
   ⟨-1,3,2,2,3⟩, ⟨-1,3,2,2,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩, ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩,
   ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩, ⟨-1,2,3,3,2⟩, ⟨1,3,3,2,2⟩,
   ⟨1,2,2,3,3⟩, ⟨-1,3,2,2,3⟩, ⟨-1,0,2,2,0⟩, ⟨1,0,0,2,2⟩, ⟨1,2,2,0,0⟩, ⟨-1,2,0,0,2⟩,
   ⟨-1,0,2,2,0⟩, ⟨1,0,0,2,2⟩, ⟨1,2,2,0,0⟩, ⟨-1,2,0,0,2⟩, ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩,
   ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩, ⟨1,2,2,3,3⟩, ⟨-1,3,2,2,3⟩, ⟨-1,2,3,3,2⟩, ⟨1,3,3,2,2⟩,
   ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩, ⟨-1,0,3,3,0⟩, ⟨1,0,0,3,3⟩,
   ⟨1,3,3,0,0⟩, ⟨-1,3,0,0,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,0,0,3,3⟩, ⟨1,3,3,0,0⟩, ⟨-1,3,0,0,3⟩] := by
  decide +kernel

private theorem slot_1 (A B : Mat K) :
    sumL (atoms 1) (Atom.value A B) = 4 * mixed A B 1 := by
  simp only [atoms_1, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one, mixed,
    omitSlot, Fin.sum_univ_four]
  ring

private theorem atoms_2 : atoms 2 =
  [⟨-1,0,1,1,0⟩, ⟨1,0,0,1,1⟩, ⟨1,1,1,0,0⟩, ⟨-1,1,0,0,1⟩, ⟨-1,0,1,1,0⟩, ⟨1,0,0,1,1⟩,
   ⟨1,1,1,0,0⟩, ⟨-1,1,0,0,1⟩, ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩, ⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩,
   ⟨-1,1,3,3,1⟩, ⟨1,3,3,1,1⟩, ⟨1,1,1,3,3⟩, ⟨-1,3,1,1,3⟩, ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩,
   ⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩, ⟨-1,1,3,3,1⟩, ⟨1,3,3,1,1⟩, ⟨-1,1,3,3,1⟩, ⟨1,3,3,1,1⟩,
   ⟨1,1,1,3,3⟩, ⟨-1,3,1,1,3⟩, ⟨1,1,1,3,3⟩, ⟨-1,3,1,1,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩,
   ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩, ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩,
   ⟨-1,1,3,3,1⟩, ⟨1,3,3,1,1⟩, ⟨1,1,1,3,3⟩, ⟨-1,3,1,1,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩,
   ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩, ⟨-1,0,3,3,0⟩, ⟨1,3,3,0,0⟩, ⟨1,0,0,3,3⟩, ⟨-1,3,0,0,3⟩] := by
  decide +kernel

private theorem slot_2 (A B : Mat K) :
    sumL (atoms 2) (Atom.value A B) = 4 * mixed A B 2 := by
  simp only [atoms_2, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one, mixed,
    omitSlot, Fin.sum_univ_four]
  ring

private theorem atoms_3 : atoms 3 =
  [⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩, ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩, ⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩,
   ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩, ⟨1,1,1,2,2⟩, ⟨-1,2,1,1,2⟩, ⟨-1,1,2,2,1⟩, ⟨1,2,2,1,1⟩,
   ⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩, ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩, ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩,
   ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩, ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩,
   ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩, ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,1,2,2,1⟩, ⟨1,2,2,1,1⟩,
   ⟨1,1,1,2,2⟩, ⟨-1,2,1,1,2⟩, ⟨1,0,0,1,1⟩, ⟨-1,1,0,0,1⟩, ⟨-1,0,1,1,0⟩, ⟨1,1,1,0,0⟩,
   ⟨-1,0,2,2,0⟩, ⟨1,2,2,0,0⟩, ⟨1,0,0,2,2⟩, ⟨-1,2,0,0,2⟩, ⟨-1,1,2,2,1⟩, ⟨1,2,2,1,1⟩,
   ⟨-1,1,2,2,1⟩, ⟨1,2,2,1,1⟩, ⟨1,1,1,2,2⟩, ⟨-1,2,1,1,2⟩, ⟨1,1,1,2,2⟩, ⟨-1,2,1,1,2⟩] := by
  decide +kernel

private theorem slot_3 (A B : Mat K) :
    sumL (atoms 3) (Atom.value A B) = 4 * mixed A B 3 := by
  simp only [atoms_3, sumL_cons, sumL_nil, Atom.value, Int.cast_neg, Int.cast_one, mixed,
    omitSlot, Fin.sum_univ_four]
  ring

theorem marked_form (A B : Mat K) (s : Idx) :
    sumL (atoms s) (Atom.value A B) = 4 * mixed A B s := by
  fin_cases s
  · exact slot_0 A B
  · exact slot_1 A B
  · exact slot_2 A B
  exact slot_3 A B

theorem mixed_zero {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 X Y) (h2 : (2 : K) ≠ 0) (a b s : Idx) :
    mixed ((Frame.ofMatrix X hx).proj a) ((Frame.ofMatrix Y hy).proj b) s = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero _ h2
  have he := atoms_zero hx hy hn s a b
  rw [marked_form] at he
  exact (mul_eq_zero.mp he).resolve_left h4

end Rota.Field4
