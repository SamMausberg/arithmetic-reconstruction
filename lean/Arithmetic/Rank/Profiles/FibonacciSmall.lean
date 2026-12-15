import Arithmetic.Rank.Profiles.FibonacciBound
import Arithmetic.Rank.Profiles.RootNumbers

/-!
A 28 by 28 polynomial matrix with irrational fractional minimum rank,
and the graph obtained from it by the integral transfer.
-/

namespace FibonacciRank.Polynomial
open NCPoly Letter
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1800000

abbrev Small := Pair ⊕ Four ⊕ (Pair ⊕ Four) ⊕ Two (Four ⊕ Four)

def small : Matrix Small Small (Expr Letter) :=
  let E := Expr.var e
  let T := Expr.var t
  let U := Expr.var u
  let V := Expr.var v
  let F := 1-E
  let p := T*E-E*T
  let q := T*U-U*T
  let r := T*V-V*T
  diagSum (diagSum (entry E) (entry (E*E-E)))
    (diagSum (four p p p p)
      (diagSum (diagSum (diagSum (entry q) (entry r)) (four q r q r))
        (penalty (diagSum
          (four (E*U-U) (U*Expr.var j-E) (U-Expr.var a*T) (Expr.var b*U-T))
          (four (F*V-V) (V*Expr.var k-F) (V-Expr.var c*(T*E)) (Expr.var d*V-T*E))))))

theorem small_size : Fintype.card Small = 28 := by
  simp [Small,Two,Four,Pair]

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

theorem rank_small (X : Letter → Matrix β β K) :
    NCPoly.rank small X = (X e).rank +
      weighted (X e) (X t) (X u) (X v) (X j) (X k) (X a) (X b) (X c) (X d) := by
  simp only [small,four,rank_diagSum,rank_entry,rank_penalty,eval_var,eval_one,eval_mul,
    eval_sub,weighted,base_error]
  omega

theorem small_le (X : Letter → Matrix β β K) :
    NCPoly.rank small X ≤ NCPoly.rank objective X := by
  rw [rank_small,rank_objective]
  have h := weighted_le (X e) (X t) (X u) (X v) (X j) (X k) (X a) (X b) (X c) (X d)
  omega

variable (K : Type*) [Field K]

theorem small_infimum :
    IsGLB (NCPoly.costs K small) ((Real.sqrt 5 - 1) / 2) ∧
      (Real.sqrt 5 - 1) / 2 ∉ NCPoly.costs K small := by
  let r := (Real.sqrt 5 - 1) / 2
  have h : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by positivity)
  have hp : 0 < r := by
    unfold r
    nlinarith [Real.sqrt_nonneg 5]
  have he : r^2+r=1 := by
    unfold r
    linarith only [h]
  have lower (v) (hv : v ∈ NCPoly.costs K small) : r < v := by
    obtain ⟨n,hn,X,rfl⟩ := hv
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hn)]
    apply lt_of_le_of_ne _ (Ne.symm (root_irrational hp he n hn _))
    have he' := (abs_le.mp (weighted_bound r hp he (X e) (X t) (X u) (X v) (X j)
      (X k) (X a) (X b) (X c) (X d))).1
    rw [Fintype.card_fin] at he'
    rw [rank_small,Nat.cast_add]
    linarith only [he']
  refine ⟨⟨fun _ hx => (lower _ hx).le, ?_⟩,fun hx => (lt_irrefl _) (lower _ hx)⟩
  intro y hy
  apply (infimum K).1.2
  rintro _ ⟨n,hn,X,rfl⟩
  have hs := hy (show (NCPoly.rank small X:ℝ)/(n:ℝ) ∈ NCPoly.costs K small from
    ⟨n,hn,X,rfl⟩)
  apply le_trans hs
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (small_le X)) (Nat.cast_nonneg _)

open RankGap.Graph922 NCPoly.Graph in
theorem small_graph :
    fractionalHaemers K (graph small) = (base small:ℝ) + (Real.sqrt 5 - 1) / 2 ∧
    Irrational (fractionalHaemers K (graph small)) ∧
    fractionalHaemers K (graph small) ∉ ratios K (graph small) := by
  obtain ⟨hv,hu⟩ := small_infimum K
  refine ⟨value small K hv, ?_, unattained small K hv hu⟩
  rw [value small K hv]
  exact golden_shift.natCast_add _

end FibonacciRank.Polynomial
