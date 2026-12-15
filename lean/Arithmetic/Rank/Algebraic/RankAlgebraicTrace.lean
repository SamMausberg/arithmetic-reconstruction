import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A direct trace-duality construction of positive integral matrices.
We first package two standard identities for a basis and its trace dual.
The indexing set may subsequently be enlarged, so the corresponding
identities are expressed for arbitrary finite families.
-/

namespace RankAlgebraic
open Module Algebra
noncomputable section
variable {K ι G : Type*} [Field K] [CharZero K] [Fintype ι]

def tr (x : K) : K := (Algebra.trace ℚ K x : K)

theorem tr_sum (x : ι → K) : tr (∑ i, x i) = ∑ i, tr (x i) := by
  simp [tr,map_sum]

theorem tr_add (x y : K) : tr (x+y) = tr x + tr y := by simp [tr]

theorem tr_sub (x y : K) : tr (x-y) = tr x - tr y := by simp [tr]

theorem tr_rat (r : ℚ) (x : K) : tr ((r:K)*x) = (r:K) * tr x := by
  have he : (r:K)*x = r • x := by simp [Algebra.smul_def]
  simp [tr,he,map_smul]

structure Dual (K ι : Type*) [Field K] [CharZero K] [Fintype ι] where
  b : ι → K
  d : ι → K
  expand : ∀ x : K, ∑ i, tr (x*d i) * b i = x
  unit : ∑ i, b i*d i = 1

namespace Dual

section Basis
variable [DecidableEq ι] [FiniteDimensional ℚ K] [Algebra.IsSeparable ℚ K]
  (a : Basis ι ℚ K)

def traceBasis := (traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) a

@[simp] theorem traceBasis_repr (x : K) (i : ι) :
    (traceBasis a).repr x i = Algebra.trace ℚ K (x*a i) := by
  simp [traceBasis,LinearMap.BilinForm.dualBasis_repr_apply,traceForm_apply]

theorem trace_unit : ∑ i, traceBasis a i * a i = 1 := by
  apply sub_eq_zero.mp
  apply traceForm_nondegenerate ℚ K
  intro x
  rw [traceForm_apply,sub_mul,one_mul,Finset.sum_mul,map_sub,map_sum,sub_eq_zero]
  conv_rhs => rw [Algebra.trace_eq_matrix_trace (traceBasis a),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,mul_comm,mul_left_comm]

def ofBasis : Dual K ι where
  b := traceBasis a
  d := a
  expand x := by
    simpa only [Algebra.smul_def,eq_ratCast,traceBasis_repr,tr] using
      (traceBasis a).sum_repr x
  unit := trace_unit a

end Basis

structure Positive (s : Dual K ι) (σ : K →ₐ[ℚ] ℝ) : Prop where
  sum : ∑ i, s.b i = 1
  b_pos : ∀ i, 0 < σ (s.b i)
  d_pos : ∀ i, 0 < σ (s.d i)

variable [Fintype G] (s : Dual K ι)

def split (g : G → K) (hg : ∑ h, g h = 1) : Dual K (G × ι) where
  b p := g p.1 * s.b p.2
  d p := s.d p.2
  expand x := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ h, g h * ∑ i, tr (x*s.d i) * s.b i := by
        simp only [Finset.mul_sum,mul_left_comm]
      _ = x := by rw [s.expand,←Finset.sum_mul,hg,one_mul]
  unit := by
    simp only [Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum,s.unit,mul_one,hg]

theorem split_sum (g : G → K) (hg : ∑ h, g h = 1)
    (hs : ∑ i, s.b i = 1) (h : G) :
    ∑ i, (s.split g hg).b (h,i) = g h := by
  simp [split,←Finset.mul_sum,hs]

theorem split_positive (σ : K →ₐ[ℚ] ℝ) (hs : s.Positive σ)
    (g : G → K) (hg : ∑ h, g h = 1) (hp : ∀ h, 0 < σ (g h)) :
    (s.split g hg).Positive σ := by
  refine ⟨?_,fun p => ?_,fun p => hs.d_pos p.2⟩
  · simp [Fintype.sum_prod_type,s.split_sum g hg hs.sum,hg]
  · change 0 < σ (g p.1 * s.b p.2)
    rw [map_mul]
    exact mul_pos (hp _) (hs.b_pos _)

end Dual
end
end RankAlgebraic
