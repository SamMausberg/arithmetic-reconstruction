import Arithmetic.Rank.Decidability.RankStrictCompiler
import Arithmetic.Rank.Decidability.RankStrictEnumerable

/-!
Unconditional recursively enumerable upper bounds for exact solutions
of polynomial systems, finite attainment of a weak fitting threshold,
and strict comparison of fractional Haemers values with rationals.
-/
namespace RankUniversal
open RankGap.Ternary.Compile Primrec

namespace Postfix
variable (K : Type*) [Field K]

def Solvable (s : Instance) := ∃ n, 0 < n ∧ HasSolution (matrix s) K n

theorem solvable_iff (s : Instance) :
    Solvable K s ↔ IsLeast (NCPoly.costs K (matrix s)) 0 := by
  constructor
  · rintro ⟨n,hn,X,h⟩
    refine ⟨⟨n,hn,X,by simp [(rank_zero_iff _ _).mpr h]⟩,?_⟩
    rintro _ ⟨m,hm,Y,rfl⟩
    positivity
  · rintro ⟨⟨n,hn,X,h⟩,_⟩
    refine ⟨n,hn,X,(rank_zero_iff _ X).mp ?_⟩
    have he := (div_eq_zero_iff.mp h.symm).resolve_right (Nat.cast_pos.mpr hn).ne'
    exact_mod_cast he

theorem zero_certificate (s : Instance) :
    Solvable K s ↔ ∃ w : Witness, Valid (ringChar K) s w ∧ w.2.1 = 0 := by
  rw [solvable_iff,least_iff]
  constructor
  · rintro ⟨⟨w,hw,h⟩,_⟩
    refine ⟨w,hw,?_⟩
    have he := (div_eq_zero_iff.mp h.symm).resolve_right (Nat.cast_pos.mpr hw.1).ne'
    exact_mod_cast he
  · rintro ⟨w,hw,h⟩
    refine ⟨⟨w,hw,by simp [ratio,h]⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    unfold ratio
    positivity

theorem solvable_re : REPred (Solvable K) := by
  have h : PrimrecPred (fun z : Instance × Witness =>
      Valid (ringChar K) z.1 z.2 ∧ z.2.2.1 = 0) :=
    (valid_prim _ fst snd).and (Primrec.eq.comp (fst.comp (snd.comp snd)) (const 0))
  exact (re_exists h).of_eq fun s => (zero_certificate K s).symm

end Postfix

namespace Graphs.Strict
open RankGap.Graph922
noncomputable section
variable (K : Type*) [Field K]

def Low (s : GraphInput) := ∃ n, 0 < n ∧ ∃ r ∈ rankSet K (graph s) n, r ≤ 3*n

def Below (x : Input) := (x.2.2:ℝ)*fractionalHaemers K (graph x.1) < x.2.1

theorem glb (s : GraphInput) : IsGLB (ratios K (graph s)) (fractionalHaemers K (graph s)) := by
  obtain ⟨r,hr⟩ := rank_minimum K s 1
  refine isGLB_csInf ⟨_,1,Nat.one_pos,r,hr.1,rfl⟩ ⟨0,?_⟩
  rintro _ ⟨n,hn,r,_,rfl⟩
  positivity

theorem low_iff (s : GraphInput) :
    Low K s ↔ Postfix.Solvable K (system s 3) :=
  exists_congr (fun n => and_congr_right (fun _ => (system_solution s 3 K n).symm))

theorem at_constant {s : GraphInput} (hs : fractionalHaemers K (graph s) = 3) :
    Low K s ↔ fractionalHaemers K (graph s) ∈ ratios K (graph s) := by
  constructor
  · rintro ⟨n,hn,r,hr,h⟩
    have h₁ : (r:ℝ)/n ≤ fractionalHaemers K (graph s) := by
      rw [hs,div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact_mod_cast h
    have he := le_antisymm ((glb K s).1 ⟨n,hn,r,hr,rfl⟩) h₁
    exact ⟨n,hn,r,hr,he⟩
  · rintro ⟨n,hn,r,hr,h⟩
    refine ⟨n,hn,r,hr,?_⟩
    have he : (r:ℝ)/n ≤ 3 := h.symm.trans hs |>.le
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)] at he
    exact_mod_cast he

theorem ratio_iff (x : Input) (n r : ℕ) (hn : 0 < n) :
    (x.2.2:ℝ)*((r:ℝ)/n) < x.2.1 ↔ x.2.2*r < x.2.1*n := by
  rw [←mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast Iff.rfl

theorem below_iff (x : Input) :
    Below K x ↔ ∃ n, 0 < n ∧ WitnessAt K x n := by
  have h := glb K x.1
  constructor
  · intro he
    have hx : ∃ y ∈ ratios K (graph x.1), (x.2.2:ℝ) * y < x.2.1 := by
      rcases Nat.eq_zero_or_pos x.2.2 with hz|hz
      · obtain ⟨r,hr⟩ := rank_minimum K x.1 1
        refine ⟨_,⟨1,Nat.one_pos,r,hr.1,rfl⟩,?_⟩
        simpa [hz,Below] using he
      · have hp : 0 < (x.2.2:ℝ) := Nat.cast_pos.mpr hz
        have hl := (lt_div_iff₀' hp).mpr he
        obtain ⟨y,hy,_,hle⟩ := h.exists_between hl
        exact ⟨y,hy,(lt_div_iff₀' hp).mp hle⟩
    obtain ⟨_,⟨n,hn,r,hr,rfl⟩,hl⟩ := hx
    exact ⟨n,hn,r,hr,(ratio_iff x n r hn).mp hl⟩
  · rintro ⟨n,hn,r,hr,hle⟩
    have hh := h.1 (show (r:ℝ)/n ∈ ratios K (graph x.1) from ⟨n,hn,r,hr,rfl⟩)
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_lt
      ((ratio_iff x n r hn).mpr hle)

theorem below_equations (x : Input) :
    Below K x ↔ Postfix.Solvable K (equations x) := by
  rw [below_iff]
  exact exists_congr (fun n => and_congr_right (fun hn => (equation_spec K x hn).symm))

theorem switch_iff (s : Postfix.Instance) :
    Low K (Three.switch s) ↔ Postfix.Solvable K s := by
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  constructor
  · rintro ⟨r,hr,h⟩
    by_contra he
    have hl := (Three.switch_profile s K hn).2 hr
    simp only [if_neg he] at hl
    omega
  · exact fun h => ⟨_,(Three.switch_membership s K n).mpr h,le_rfl⟩

theorem below_three (x : Input) : Below K x ↔ Low K (three x) :=
  (below_equations K x).trans (switch_iff K _).symm

theorem low_re : REPred (Low K) :=
  re_reduces ⟨fun s => system s 3,(system_prim.comp Primrec.id (const 3)).to_comp,
    low_iff K⟩ (Postfix.solvable_re K)

theorem below_re : REPred (Below K) :=
  re_reduces ⟨equations,equations_prim.to_comp,below_equations K⟩ (Postfix.solvable_re K)

end
end Graphs.Strict
end RankUniversal
