import Arithmetic.Rank.Operators.RankChannelTransfer
import Arithmetic.Rank.Operators.RankRatioChoi

/-! The Choi-matrix rank bound specialized to complex channels. -/
namespace RankChannel
noncomputable section
variable {I J β : Type*} [Fintype I] [Fintype J] [Fintype β]

def choi (F : Op I J) := RankRatio.choi F

theorem choi_upper (F : Op I J) (X : Mat (I × β)) :
    (amp β F X).rank ≤ (choi F).rank * X.rank := RankRatio.choi_upper F X

theorem raw_eq (F : Op I J) : raw F = RankRatio.raw F := rfl

end
end RankChannel
