import Arithmetic.Bases.RepeatedPoints.RotaFullAssemble
import Arithmetic.Bases.RepeatedPoints.RotaFullRows
import Arithmetic.Bases.RepeatedPoints.RotaFullFlats
import Arithmetic.Bases.RepeatedPoints.RotaFullBlocks
import Arithmetic.Bases.RepeatedPoints.RotaFullFrame

/-! All components of the unrestricted multiplicity theorem, except for
the active row solver. -/
noncomputable section
open scoped Classical
universe u v
namespace Rota.Girth
open Full

theorem unrestricted_girth_of_mobile
    (mobile : ∀ (β : Type u) (ι : Type v) [Fintype β] [Fintype ι], MoveAssertion β ι)
    {β : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid β) (B : ι → Set β) (d : ℕ)
    (hbig : (2*10^150*(10^150)^300)^100 * d ≤ Fintype.card ι)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hg : ∀ X ⊆ ⋃ i, B i, X.ncard ≤ Fintype.card ι - d → M.Indep X) :
    Rearrangement M B :=
  unrestricted_girth_of groups flats blocks frame mobile M B d hbig hr hb hg

end Rota.Girth
