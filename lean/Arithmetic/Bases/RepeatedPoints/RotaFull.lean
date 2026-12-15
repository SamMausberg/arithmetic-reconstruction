import Arithmetic.Bases.RepeatedPoints.RotaFullOfMobile
import Arithmetic.Bases.RepeatedPoints.RotaFullMobile

/-! # Rota's basis conjecture for matroids of high girth

There is no restriction on repetitions across the input bases. The ground
set may be infinite. Only independence of sufficiently small subsets of
the points occurring in the input is needed.
-/

namespace Rota.Girth

theorem unrestricted_girth {β ι : Type*} [Fintype ι]
    (M : Matroid β) (B : ι → Set β) (d : ℕ)
    (hbig : (2*10^150*(10^150)^300)^100 * d ≤ Fintype.card ι)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hg : ∀ X ⊆ ⋃ i, B i, X.ncard ≤ Fintype.card ι - d → M.Indep X) :
    Rearrangement M B :=
  unrestricted_girth_of_mobile Full.mobile M B d hbig hr hb hg

end Rota.Girth
