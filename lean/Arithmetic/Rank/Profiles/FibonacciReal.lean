import Arithmetic.Rank.Profiles.FibonacciInfimum
import Mathlib.Data.Real.Sqrt

/-!
Explicit real-valued, all-field corollary, including nonattainment.
-/

namespace FibonacciRank

theorem fibonacci_real_infimum (K : Type*) [Field K] :
    IsGLB (costs K ℝ) ((Real.sqrt 5 - 1) / 2) ∧
      (Real.sqrt 5 - 1) / 2 ∉ costs K ℝ := by
  have h : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by positivity)
  have hn := Real.sqrt_nonneg 5
  have hp : 0 < (Real.sqrt 5 - 1) / 2 := by nlinarith
  have he : ((Real.sqrt 5 - 1) / 2)^2 + (Real.sqrt 5 - 1) / 2 = 1 := by
    linarith only [h]
  exact fibonacci_infimum K (fun x => exists_nat_gt x) _ hp he

end FibonacciRank
