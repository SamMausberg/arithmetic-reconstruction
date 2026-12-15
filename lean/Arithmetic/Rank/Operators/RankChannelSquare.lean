import Arithmetic.Rank.Operators.RankChannelChoi
import Arithmetic.Rank.Operators.RankRatioSquare

/-!
The upper ratio is attained in finite dimension. On square channels the
same holds for the unrestricted lower ratio.
-/
namespace RankChannel
open RankLinear
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem choi_max [Nonempty I] (F : Op I J) :
    IsGreatest (allLevels (raw F)) (choi F).rank := RankRatio.choi_max F

theorem invertible [Nonempty J] (F : Op I J) (G : Op J I)
    (h : Function.LeftInverse G F) (k : Function.LeftInverse F G) :
    0 < (choi G).rank ∧ (1:ℝ)/(choi G).rank ∈ raw F (Fintype.card J) ∧
      IsLeast (allLevels (raw F)) (1/(choi G).rank) := RankRatio.invertible F G h k

theorem square [Nonempty I] (F : Op I I) :
    ∃ d ≤ Fintype.card I, 0 < d ∧ ∃ x : ℝ,
      (x = 0 ∨ ∃ q : ℕ, 0 < q ∧ x = 1/q) ∧ x ∈ raw F d ∧
      IsLeast (allLevels (raw F)) x := RankRatio.square F

end
end RankChannel
