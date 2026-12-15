import Arithmetic.Bases.Arrays.RotaMarked
import Arithmetic.Bases.Exchanges.RotaTreePrepSparse

/-!
# A planted square covering every short circuit

The frozen labels are assigned by the width theorem on the block lifts.
They contain every short circuit, while the frozen part of any individual
column is independent and spans the contraction for its block.
-/

noncomputable section
namespace Rota.Girth
open Set Matroid Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c : α → ι} {n d : ℕ} {W : Set α}

theorem ShortCover.planting (hW : ShortCover M c W n d)
    (hd : 0 < d) (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hα : Fintype.card α = n^2) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    ∃ A P, Layout c A ∧ ∀ X, Best M c A P X →
      Boundary M c P X n ∧ Nonempty (Reserve M c P X n d) := by
  obtain ⟨S⟩ := hW.batches hd hbig hι hα hM hr hc
  obtain ⟨D⟩ := Marked.existence S hι hM hr hc
  have hprep : Prepared M D.A D.P n d :=
    ⟨⟨hd,le_rfl,hbig,by omega⟩,hι,hM,hr,D.thin,D.clean,fun C hC hs => (hW.covers C hC hs).trans D.marked⟩
  refine ⟨D.A,D.P,D.layout,?_⟩
  intro X hX
  have hp := hprep.update hX.fixed
  refine ⟨hp.boundary hα,⟨⟨D.F,D.Z,hX.layout,hι,hr,hd,hbig,D.closed,D.spread,(fun j => by have := D.mass j; omega),
    fun j _ => hW.high hM (D.ignored j),?_,?_,D.forbidden,
    fun j => (hp.nonflex_count hα hX.layout j).trans (by omega)⟩⟩⟩
  · intro j H hh
    apply D.full
    intro i hi
    rw [← hX.fixed _ _ hi]
    exact hh i hi
  · intro i l hf j
    rw [hX.fixed i l hf]
    exact D.labelled i l hf j

end Rota.Girth
