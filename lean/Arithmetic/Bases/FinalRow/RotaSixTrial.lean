import Arithmetic.Bases.FinalRow.RotaSixVerify
import Arithmetic.Bases.FinalRow.RotaSixBinary
import Arithmetic.Bases.FinalRow.RotaSixOdd

/-! A single six-triple design works over every field, up to
relabeling the coordinates and the columns of the two input matrices. -/
noncomputable section
namespace Rota.Six
open Bits
variable {K : Type*} [Field K]

theorem no_failure {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : ¬ Failure X Y := by
  intro h
  by_cases h2 : (2 : K) = 0
  · apply binary_case h2 _ target_valid hx hy h
    intro A B hc
    have he := rep_total h2 hc witnesses legal_witnesses
    rwa [checked] at he
  exact odd_case h2 hx hy h

theorem independent_normals {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ e s t : Perm, (trial (rows e X) (rows e Y) s t).det ≠ 0 := by
  have h := no_failure hx hy
  unfold Failure at h
  push_neg at h
  exact h

end Rota.Six
