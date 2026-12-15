import Arithmetic.Rank.Pairs.RankTwistRunner
import Arithmetic.Rank.Pairs.RankStarOrder
import Mathlib.RingTheory.Nilpotent.Basic

/-! The three polynomial probes uniformly recover a common tensor factor. -/
noncomputable section
namespace RankTwist
open Matrix RankLoop Orbit.Radical
open scoped Kronecker

def sample {T : Type} [Mul T] [Add T] [Sub T] [OfNat T 1] (X : Fin 2 → T) :
    Fin 3 → T :=
  ![f (X 0) * f (X 0), f (X 0) * j (X 0) (X 1), j (X 0) (X 1) * j (X 0) (X 1)]

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
  {M : Pair D K} (hm : Relations M)
namespace Jet

theorem eval_x (M : Pair D K) : eval M (x K) = twist M 0 := by simp [x,eval,twist]
theorem eval_y (M : Pair D K) : eval M (y K) = twist M 1 := by simp [y,eval,twist]

include hm

theorem eval_f : eval M (f (x K)) = f (twist M 0) := by
  simp only [f,eval_sub,eval_mul M hm,eval_x,eval_one]

theorem eval_g : eval M (g (y K)) = g (twist M 1) := by
  simp only [g,eval_add,eval_sub,eval_mul M hm,eval_y,eval_one]

theorem eval_h : eval M (gap (x K) (y K)) = gap (twist M 0) (twist M 1) := by
  simp only [gap,eval_sub,eval_add,eval_mul M hm,eval_x,eval_y,eval_one]

theorem eval_j : eval M (j (x K) (y K)) = j (twist M 0) (twist M 1) := by
  simp only [j,eval_mul M hm,eval_x,eval_g hm]

theorem unit {X : Jet K} (h : X.c = 0) : IsUnit (1 + eval M X) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨3,?_⟩
  rw [pow_succ,pow_two,←eval_mul M hm,←eval_mul M hm,cube_zero h,eval_zero]

end Jet

open Jet
include hm

theorem recovered (i : Fin 3) : sample (twist M) i = (coeff K * coeff K) ⊗ₖ Orbit.Radical.pull M i := by
  fin_cases i
  · change f (twist M 0) * f (twist M 0) = _ ⊗ₖ (M 0 * M 0)
    rw [←Jet.eval_f hm,←eval_mul M hm,product (fc K) (fc K),fa,fb]
    simp [eval]
  · change f (twist M 0) * j (twist M 0) (twist M 1) = _ ⊗ₖ (M 0 * M 1)
    rw [←Jet.eval_f hm,←Jet.eval_j hm,←eval_mul M hm,product (fc K) (jc K),fa,fb,ja,jb]
    simp [eval]
  · change j (twist M 0) (twist M 1) * j (twist M 0) (twist M 1) = _ ⊗ₖ (M 1 * M 1)
    rw [←Jet.eval_j hm,←eval_mul M hm,product (jc K) (jc K),ja,jb]
    simp [eval]

omit hm in
theorem split_unit {A B : Matrix D D K} (h : IsUnit (A*B)) : IsUnit A ∧ IsUnit B := by
  simpa only [isUnit_iff_isUnit_det,det_mul,IsUnit.mul_iff] using h

theorem position : RankStar.Position (twist M) := by
  have a := Jet.unit hm (fc K)
  have b := Jet.unit hm (gc K)
  have c := Jet.unit hm (hc K)
  rw [Jet.eval_f hm] at a
  rw [Jet.eval_g hm] at b
  rw [Jet.eval_h hm] at c
  have af (X : Matrix (Fin 3 × D) (Fin 3 × D) K) : 1 + f X = X * (X-1) * (X+1) := by
    unfold f; noncomm_ring
  have bg (Y : Matrix (Fin 3 × D) (Fin 3 × D) K) : 1 + g Y = Y * (Y-1) * (Y-1) := by
    unfold g; noncomm_ring
  rw [af] at a
  rw [bg] at b
  simp [gap] at c
  have aa := split_unit (split_unit a).1
  have bb := split_unit (split_unit b).1
  exact ⟨aa.1,bb.1,aa.2,bb.2,(split_unit c).1⟩

end RankTwist
