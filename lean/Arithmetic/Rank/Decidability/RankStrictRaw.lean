import Arithmetic.Rank.Decidability.RankStrictDefect
import Arithmetic.Rank.Decidability.RankGraphComplete

/-!
One finite graph compares an arbitrary fractional Haemers value with
a rational threshold. Strict inequality, equality, and strict reverse
inequality give, respectively, attained three, unattained three, and
a value strictly above three. The factor of comparison is computable.
A second graph realizes the exact positive part up to an integral shift.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Ternary Postfix
noncomputable section

def raw (x : Input) := Three.raw (equations x)
def factor (x : Input) := Three.factor (equations x)
def positive (x : Input) := Graphs.produce (equations x)
def shift (x : Input) := Graphs.base (equations x)

theorem raw_prim : Primrec raw := Three.raw_primitive.comp equations_prim
theorem factor_prim : Primrec factor := Three.factor_primitive.comp equations_prim
theorem positive_prim : Primrec positive := produce_prim.comp equations_prim
theorem shift_prim : Primrec shift := base_prim.comp equations_prim

variable (K : Type*) [Field K] (x : Input)

theorem positive_value :
    fractionalHaemers K (Graphs.graph (positive x)) = (shift x:ℝ)+defect K x :=
  (effective K).glb _ (defect_glb K x)

theorem raw_size {n r : ℕ} (hn : 0 < n)
    (hr : IsLeast (rankSet K (Graphs.graph x.1) n) r) :
    ∃ d : ℕ, IsLeast (rankSet K (Graphs.graph (raw x)) n) (3*n+d) ∧
      d ≤ 1+x.2.2*r-x.2.1*n ∧ 1+x.2.2*r-x.2.1*n ≤ factor x*d :=
  Three.raw_transfer _ _ (equation_profile K x hn hr)

theorem raw_bounds :
    3 + defect K x/(factor x:ℝ) ≤ fractionalHaemers K (Graphs.graph (raw x)) ∧
      fractionalHaemers K (Graphs.graph (raw x)) ≤ 3+defect K x := by
  have h := Raw.numerical (matrix (equations x)) K
  rw [(defect_glb K x).csInf_eq (Raw.costs_ne _ _)] at h
  rw [raw,Three.raw_limits,factor,Three.factor_eq]
  exact h

theorem raw_three : fractionalHaemers K (Graphs.graph (raw x)) = 3 ↔
    (x.2.2:ℝ)*fractionalHaemers K (Graphs.graph x.1) ≤ x.2.1 := by
  rw [raw,Three.raw_limits,Raw.value_iff,(defect_glb K x).csInf_eq (Raw.costs_ne _ _)]
  unfold defect gap
  rw [←sub_nonpos]
  constructor
  · intro h
    exact (le_max_right _ _).trans_eq h
  · exact max_eq_left

theorem raw_attained :
    (fractionalHaemers K (Graphs.graph (raw x)) = 3 ∧
      fractionalHaemers K (Graphs.graph (raw x)) ∈ ratios K (Graphs.graph (raw x))) ↔
      Below K x := by
  constructor
  · rintro ⟨h,hm⟩
    rw [h] at hm
    obtain ⟨n,hn,r,hr,he⟩ := hm
    have he' : r = 3*n := by
      have hm := (div_eq_iff (Nat.cast_pos.mpr hn).ne').mp he.symm
      exact_mod_cast hm
    subst r
    rw [raw,Three.raw_membership] at hr
    exact (below_equations K x).mpr ⟨n,hn,hr⟩
  · intro h
    have he := (raw_three K x).mpr (le_of_lt h)
    refine ⟨he,?_⟩
    obtain ⟨n,hn,h₀⟩ := (below_equations K x).mp h
    refine ⟨n,hn,3*n,(Three.raw_membership _ K n).mpr h₀,?_⟩
    rw [he,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

theorem raw_equal :
    (fractionalHaemers K (Graphs.graph (raw x)) = 3 ∧
      fractionalHaemers K (Graphs.graph (raw x)) ∉ ratios K (Graphs.graph (raw x))) ↔
      (x.2.2:ℝ)*fractionalHaemers K (Graphs.graph x.1) = x.2.1 := by
  constructor
  · rintro ⟨h,hn⟩
    apply le_antisymm ((raw_three K x).mp h)
    by_contra! hl
    exact hn ((raw_attained K x).mpr hl).2
  · intro h
    have he := (raw_three K x).mpr h.le
    exact ⟨he,fun hn => h.not_lt ((raw_attained K x).mp ⟨he,hn⟩)⟩

theorem raw_above :
    3 < fractionalHaemers K (Graphs.graph (raw x)) ↔
      (x.2.1:ℝ) < (x.2.2:ℝ)*fractionalHaemers K (Graphs.graph x.1) := by
  have hp : 0 ≤ defect K x := le_max_left _ _
  have h₀ : 3 ≤ fractionalHaemers K (Graphs.graph (raw x)) :=
    (le_add_of_nonneg_right (div_nonneg hp (Nat.cast_nonneg _))).trans (raw_bounds K x).1
  rw [lt_iff_le_and_ne,and_iff_right h₀,ne_eq,eq_comm,raw_three,not_le]

end
end RankUniversal.Graphs.Strict
