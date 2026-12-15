import Arithmetic.Rank.Operators.RankChannelSquare
import Arithmetic.Rank.Operators.RankRatioProduct

/-! Tensor products preserve channels and exactly multiply unrestricted ratios. -/
namespace RankChannel
open RankLinear
open RankRatio (product second fibre start middle rotate)
open scoped Matrix ComplexOrder
noncomputable section
variable {I J L M : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  {F : Op I J} {G : Op L M}

theorem product_cp (hf : CP F) (hg : CP G) : CP (product F G) := by
  intro β _ X hx
  have hs : (start X).PosSemidef := hx.submatrix (rotate I L β).symm
  let e := (rotate I M β).symm.trans (Equiv.prodAssoc I M β)
  have hm : (middle G X).PosSemidef := (hg _ _ hs).submatrix e.symm
  exact (hf _ _ hm).submatrix (Equiv.prodAssoc J M β)

theorem product_channel (hf : Channel F) (hg : Channel G) : Channel (product F G) := by
  refine ⟨product_cp hf.1 hg.1,?_⟩
  intro X
  have h₁ (Y : Mat (I × M)) :
      (amp M F Y).trace = Y.trace := by
    simp only [Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply,amp_apply]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := I))]
    apply Finset.sum_congr rfl
    intro m _
    exact hf.2 (slice Y m m)
  have h₂ : (second I G X).trace = X.trace := by
    simp only [Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact hg.2 (fibre X i i)
  exact (h₁ _).trans h₂

theorem product_value [Nonempty I] [Nonempty L] (F : Op I J) (G : Op L M) :
    delta (raw (product F G)) = delta (raw F) * delta (raw G) :=
  RankRatio.product_lower F G

theorem product_attainment [Nonempty I] [Nonempty L] (hf : Function.Injective F)
    (hg : Function.Injective G) :
    delta (raw (product F G)) ∈ allLevels (raw (product F G)) ↔
      delta (raw F) ∈ allLevels (raw F) ∧ delta (raw G) ∈ allLevels (raw G) :=
  RankRatio.attainment F G hf hg

end
end RankChannel
