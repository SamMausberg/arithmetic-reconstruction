import Arithmetic.Bases.Exceptional.RotaTwoRowsSystem

/-!
# The two parts of a split colored row

In a split system every slot offers exactly the same unordered partition of
the row. Therefore any allowed element can be prescribed in one slot.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
variable {B : Finset α} {c : ι → α → Bool} {u w : Word ι} {i : ι} {x y : α}

/-- All elements on the selected side of at least one slot. -/
def part (B : Finset α) (c : ι → α → Bool) (u : Word ι) : Finset α :=
  (sel univ u).biUnion (sides B c)

theorem part_subset (B : Finset α) (c : ι → α → Bool) (u : Word ι) : part B c u ⊆ B :=
  sides_subset _ _ _

theorem part_card (hu : SplitAt (sys B c) univ u) :
    2 * (part B c u).card = Fintype.card ι := hu.1.trans card_univ

theorem part_nonempty [Nonempty ι] (hu : SplitAt (sys B c) univ u) :
    (part B c u).Nonempty := by
  have := part_card hu
  have := Fintype.card_pos (α := ι)
  exact card_pos.mp (by omega)

theorem part_eq (hB : B.card = Fintype.card ι) (hu : SplitAt (sys B c) univ u) (i : ι) :
    sides B c (i,u i) = part B c u := by
  have he := (hu.same (valid hB c) (mem_univ i)).1.eq
  rw [sys_apply, sys_apply, req, singleton_biUnion] at he
  apply eq_of_subset_of_card_le _ he.ge
  exact fun x hx ↦ mem_biUnion.mpr ⟨(i,u i), mem_sel.mpr ⟨mem_univ _,rfl⟩, hx⟩

theorem mem_part (hB : B.card = Fintype.card ι) (hu : SplitAt (sys B c) univ u) (i : ι) :
    x ∈ part B c u ↔ x ∈ B ∧ c i x = u i := by
  rw [← part_eq hB hu i, mem_sides]

theorem part_union [Nonempty ι] (hB : B.card = Fintype.card ι)
    (hu : SplitAt (sys B c) univ u) : part B c u ∪ part B c (opposite u) = B := by
  let i := Classical.arbitrary ι
  ext x
  rw [mem_union, mem_part hB hu i, mem_part hB hu.swap i, opposite_apply]
  cases c i x <;> cases u i <;> simp

theorem same_colors (hB : B.card = Fintype.card ι) (hu : SplitAt (sys B c) univ u)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : c i x = c i y) (j : ι) : c j x = c j y := by
  have he : x ∈ part B c u ↔ y ∈ part B c u := by
    rw [mem_part hB hu i, mem_part hB hu i, hxy]
    simp [hx, hy]
  rw [mem_part hB hu j, mem_part hB hu j] at he
  simp only [hx, hy, true_and] at he
  cases h1 : c j x <;> cases h2 : c j y <;> cases h3 : u j <;> simp_all

theorem prescribe [Nonempty α] (hB : B.card = Fintype.card ι) (hu : SplitAt (sys B c) univ u)
    (hw : Feas (sys B c) univ w) (hx : x ∈ B) (he : c i x = w i) :
    ∃ s, Places B c w s ∧ s i = x := by
  obtain ⟨s, hs⟩ := place hw
  obtain ⟨k, rfl⟩ := hs.toOrders.onto hB hx
  have hc : c k (s i) = c k (s k) :=
    same_colors hB hu (hs.mem i) hx ((hs.color i).trans he.symm) k
  refine ⟨s ∘ Equiv.swap i k,
    ⟨⟨hs.inj.comp (Equiv.swap i k).injective, fun _ ↦ hs.mem _⟩, fun j ↦ ?_⟩, by simp⟩
  by_cases hji : j = i
  · subst j
    simpa using he
  by_cases hjk : j = k
  · subst j
    simpa using hc.trans (hs.color k)
  simp [Equiv.swap_apply_of_ne_of_ne hji hjk, hs.color]

end Rota.TwoRows
