import Arithmetic.Bases.LabelledGirth.RotaGirthLayout
import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef

/-!
# Planting bases in matching blocks
The matroids used by different blocks may be unrelated. The colour
of a block is just an index and need not itself belong to that block.
-/
noncomputable section
namespace Rota.Girth
open Matroid

variable {α ι : Type*} [Fintype ι] {n d a p : ℕ}
  {M : Matroid α} {c : α → ι}

namespace Seeds

variable (S : Seeds n d a p M c)

def part (k : ι) (i : fiber S.block k) := S.D i.val

theorem pack_part (k : ι) :
    ∃ g : Labels (S.part k) → fiber S.block k,
      (∀ j, Set.InjOn Sigma.fst (fiber g j)) ∧
      (∀ j, (M.contract (S.F j.val)).IsBase (point '' (fiber g j))) := by
  classical
  by_cases h : ∃ j, S.block j = k
  · obtain ⟨j,rfl⟩ := h
    have hh (i : fiber S.block (S.block j)) :
        (M.contract (S.F j)).IsBase (S.part _ i) := by
      rw [← S.common i.val j i.property]
      exact S.base i.val
    have hw : 4*(n-rk M (S.F j)) ≤ Fintype.card (fiber S.block (S.block j)) + 3 := by
      have hn : 4*d ≤ (fiber S.block (S.block j)).ncard := S.wide j
      rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hn
      have hs := S.high j
      omega
    obtain ⟨g,hg,-,hg'⟩ := width _ _ hh _ (S.qrank j) hw
    refine ⟨g,hg,fun j' => ?_⟩
    rw [S.common j'.val j j'.property]
    exact hg' j'
  · exact ⟨Sigma.fst,fun j => (h ⟨j.val,j.property⟩).elim,
      fun j => (h ⟨j.val,j.property⟩).elim⟩

theorem pack :
    ∃ g : ∀ i, S.D i → ι, (∀ i, Function.Injective (g i)) ∧
      (∀ i x, S.block i = S.block (g i x)) ∧
      (∀ j, (M.contract (S.F j)).IsBase
        {x | ∃ (i : ι) (z : S.D i), g i z = j ∧ z.val = x}) := by
  choose b hb hB using S.pack_part
  let g (i : ι) (x : S.D i) := (b (S.block i) ⟨⟨i,rfl⟩,x⟩).val
  have glue (k : ι) (i : fiber S.block k) (x : S.D i.val) :
      g i.val x = (b k ⟨i,x⟩).val := by
    obtain ⟨i,hi⟩ := i
    change S.block i = k at hi
    subst k
    rfl
  have dest (i : ι) (x : S.D i) : S.block i = S.block (g i x) :=
    (b (S.block i) ⟨⟨i,rfl⟩,x⟩).property.symm
  refine ⟨g, ?_,dest,?_⟩
  · intro i x y h
    let u : Labels (S.part (S.block i)) := ⟨⟨i,rfl⟩,x⟩
    let v : Labels (S.part (S.block i)) := ⟨⟨i,rfl⟩,y⟩
    have hv : b (S.block i) v = b (S.block i) u := Subtype.ext h.symm
    have he := hb (S.block i) (b (S.block i) u) (x₁ := u) (x₂ := v) rfl hv rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · intro j
    let z : fiber S.block (S.block j) := ⟨j,rfl⟩
    convert hB _ z using 1
    ext x
    constructor
    · rintro ⟨i,y,hy,rfl⟩
      let v : fiber S.block (S.block j) := ⟨i,(dest i y).trans (congrArg S.block hy)⟩
      refine ⟨⟨v,y⟩,?_,rfl⟩
      exact Subtype.ext ((glue _ v y).symm.trans hy)
    · rintro ⟨⟨i,y⟩,hy,rfl⟩
      change b _ ⟨i,y⟩ = z at hy
      exact ⟨i.val,y,(glue _ i y).trans (congrArg Subtype.val hy),rfl⟩

end Seeds
end Rota.Girth
