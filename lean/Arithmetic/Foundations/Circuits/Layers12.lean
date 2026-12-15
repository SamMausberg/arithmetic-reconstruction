import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Disjoint

/-! Binary layers on d + 1 parts. Each shift vector gives a perfect
matching of the layer sets. The matchings partition the whole table. -/

namespace Layers

abbrev Bits (s : ℕ) := Fin s → Bool
abbrev Shifts (s d : ℕ) := Fin d → Bits s
abbrev Entry (s d : ℕ) := Fin (d+1) → Bits s

variable {s d : ℕ}

def add (x y : Bits s) : Bits s := fun i => xor (x i) (y i)

theorem cancel_left (x y : Bits s) : add x (add x y) = y := by
  funext i
  change xor (x i) (xor (x i) (y i)) = y i
  cases x i <;> cases y i <;> rfl

theorem cancel_right (x y : Bits s) : add (add x y) y = x := by
  funext i
  change xor (xor (x i) (y i)) (y i) = x i
  cases x i <;> cases y i <;> rfl

/-- The first part records j. Each remaining part adds its own shift. -/
def write (u : Shifts s d) (j : Bits s) : Entry s d :=
  Fin.cases j (fun i => add j (u i))

def read (z : Entry s d) : Shifts s d :=
  fun i => add (z 0) (z i.succ)

theorem read_write (u : Shifts s d) (j : Bits s) : read (write u j) = u := by
  funext i
  exact cancel_left j (u i)

theorem write_read (z : Entry s d) : write (read z) (z 0) = z := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · exact cancel_left (z 0) (z k.succ)

/-- All shifts, together with one starting layer, index the full table. -/
def layerEquiv (s d : ℕ) : (Shifts s d × Bits s) ≃ Entry s d where
  toFun p := write p.1 p.2
  invFun z := (read z, z 0)
  left_inv p := Prod.ext (read_write p.1 p.2) rfl
  right_inv := write_read

theorem unique_shift (z : Entry s d) : ∃! u, ∃ j, write u j = z := by
  refine ⟨read z, ⟨z 0, write_read z⟩, ?_⟩
  rintro u ⟨j, rfl⟩
  exact (read_write u j).symm

/-- Every vertex in a fixed part is used once at each fixed shift. -/
theorem coordinate_involutive (u : Shifts s d) (i : Fin (d+1)) :
    Function.Involutive (fun j => write u j i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact fun _ => rfl
  · exact fun j => cancel_right j (u k)

theorem coordinate_injective (u : Shifts s d) (i : Fin (d+1)) :
    Function.Injective (fun j => write u j i) :=
  (coordinate_involutive u i).injective

theorem coordinate_bijective (u : Shifts s d) (i : Fin (d+1)) :
    Function.Bijective (fun j => write u j i) :=
  (coordinate_involutive u i).bijective

/-- Part labels are part of vertex identity. -/
def vertices (z : Entry s d) : Set (Fin (d+1) × Bits s) := {p | z p.1 = p.2}

theorem disjoint_entries (u : Shifts s d) {j j' : Bits s} (h : j ≠ j') :
    Disjoint (vertices (write u j)) (vertices (write u j')) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact h (coordinate_injective u p.1 (Eq.trans hp (Eq.symm hp')))

variable {Alphabet Group Run Alternative : Type*}
  (shiftCode : (Alphabet × Group) ≃ Shifts s d)
  (layerCode : (Run × Alternative) ≃ Bits s)

/-- Arbitrary bijective labels for the shifts and for the starting layer. -/
def address :
    ((Alphabet × Group) × (Run × Alternative)) ≃ Entry s d :=
  (Equiv.prodCongr shiftCode layerCode).trans (layerEquiv s d)

theorem unique_read (z : Entry s d) :
    ∃! p : (Alphabet × Group) × (Run × Alternative),
      write (shiftCode p.1) (layerCode p.2) = z := by
  let e := address shiftCode layerCode
  refine ⟨e.symm z, e.apply_symm_apply z, ?_⟩
  intro p hp
  exact e.injective (Eq.trans hp (e.apply_symm_apply z).symm)

theorem alternatives_disjoint (a : Alphabet) (g : Group)
    {x y : Run × Alternative} (h : x ≠ y) :
    Disjoint (vertices (address shiftCode layerCode ((a,g), x)))
      (vertices (address shiftCode layerCode ((a,g), y))) :=
  disjoint_entries (shiftCode (a,g)) (fun eq => h (layerCode.injective eq))

/-- Once the layer at each selected vertex is fixed, any entry using
only the released vertices must read precisely the requested address. -/
theorem forced_read (p q : (Alphabet × Group) × (Run × Alternative))
    (h : vertices (address shiftCode layerCode p) ⊆
         vertices (address shiftCode layerCode q)) : p = q := by
  apply (address shiftCode layerCode).injective
  funext i
  exact (h (show (i, address shiftCode layerCode p i) ∈
      vertices (address shiftCode layerCode p) from rfl) :
      address shiftCode layerCode q i = address shiftCode layerCode p i).symm


end Layers
