import Arithmetic.Bases.Types.RotaDensePrefix
import Arithmetic.Bases.Types.RotaDenseAssemble

/-! # Rota's basis conjecture for dense repeated types -/
noncomputable section
open scoped Classical
namespace Rota

/-- Arbitrary repeated input bases whose multiplicities all meet a polynomial
lower bound. Their points may overlap arbitrarily. -/
theorem repeated_dense {α ι : Type*} [Fintype ι] (M : Matroid α) (B : ι → Set α)
    (k : ℕ) (hk : 100 ≤ k)
    (hn : Dense.threshold k ((Set.range B).ncard - 1) ≤ Fintype.card ι)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hcount : ∀ i, Fintype.card ι ≤ k*{j | B j = B i}.ncard) :
    Rearrangement M B :=
  repeated_dense_of Dense.projected_prefix M B k hk hn hr hb hcount

end Rota
