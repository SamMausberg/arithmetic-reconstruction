import Arithmetic.Rank.Machines.RankClockEncode
import Arithmetic.Rank.Machines.RankClockInfimum

/-!
A fully explicit finite block-polynomial objective, including all error
charges. Its normalized minimum is transcendental in characteristic zero.
-/

namespace RankClock.Polynomial
open NCPoly Module
noncomputable section

abbrev Four (I : Type) := (I ⊕ I) ⊕ (I ⊕ I)
abbrev Rows := Bool ⊕ Four Failure
abbrev Cols := Unit ⊕ Four Unit

def objective : Matrix Rows Cols (Expr Letter) :=
  let G := diagSum (stack rel) (stack rel)
  diagSum (stack target) (diagSum G G)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem size : Fintype.card Letter = 26 ∧ Fintype.card Failure = 36 ∧
    Fintype.card Rows = 146 ∧ Fintype.card Cols = 5 := by decide

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

theorem rank_formula (X : Letter → Matrix β β K) :
    NCPoly.rank objective X =
      finrank K (β → K) - finrank K (common target (actions X)) +
        4*(finrank K (β → K) - finrank K (common rel (actions X))) := by
  simp only [objective,rank_diagSum,rank_stack]
  omega

theorem decoded_rank (X : Letter → Matrix β β K) :
    NCPoly.rank objective X = (decode (actions X)).rawCost := by
  rw [rank_formula,target_eq]
  rfl

theorem encoded_rank (s : System K (β → K)) :
    NCPoly.rank objective (matrices (encode s)) ≤ s.rawCost := by
  rw [rank_formula,actions_matrices,encode_target,System.rawCost,System.v,System.loss]
  have he := Submodule.finrank_mono (encode_good s)
  omega

variable (K : Type*) [Field K]

theorem decode_costs : NCPoly.costs K objective ⊆ RankClock.costs K := by
  rintro w ⟨n,hn,X,rfl⟩
  refine ⟨n,hn,decode (actions X),?_⟩
  rw [decoded_rank,System.score,finrank_pi,Fintype.card_fin]

theorem encode_costs {w : ℝ} (hw : w ∈ RankClock.costs K) :
    ∃ v ∈ NCPoly.costs K objective, v ≤ w := by
  obtain ⟨n,hn,s,rfl⟩ := hw
  refine ⟨_,⟨n,hn,matrices (encode s),rfl⟩,?_⟩
  rw [System.score,finrank_pi,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (encoded_rank s)) (by positivity)

variable [CharZero K]

/-- The infimum of normalized ranks is transcendental and unattained. -/
theorem infimum :
    IsGLB (NCPoly.costs K objective) (5/4 - liouvilleNumber 4) ∧
    (5/4 - liouvilleNumber 4) ∉ NCPoly.costs K objective ∧
    Transcendental ℤ (5/4 - liouvilleNumber 4) := by
  rw [show (5:ℝ)/4 - liouvilleNumber 4 = 1-γ by unfold γ; ring]
  obtain ⟨hg,hn,ht⟩ := RankClock.clock_infimum K
  refine ⟨⟨?_,?_⟩,fun hw => hn (decode_costs K hw),ht⟩
  · intro v hv
    exact hg.1 (decode_costs K hv)
  · intro v hv
    apply hg.2
    intro w hw
    obtain ⟨u,hu,huw⟩ := encode_costs K hw
    exact (hv hu).trans huw

end
end RankClock.Polynomial
