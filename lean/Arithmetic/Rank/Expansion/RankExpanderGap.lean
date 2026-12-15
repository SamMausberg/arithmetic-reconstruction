import Arithmetic.Rank.Expansion.RankExpanderBoundary
import Mathlib.Tactic.Module

/-!
The Hilbert--Schmidt gap relative to the commutant implies the
projection test. Symmetrizing an approximant preserves the estimate.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

def Gap [Fintype ι] (U : ι → End ℂ V) (κ : ℝ) : Prop :=
  ∀ B : End ℂ V, ∃ A : End ℂ V, (∀ i, Commute A (U i)) ∧
    4 * κ * Fintype.card ι * hs2 (B - A) ≤ energy U B

def symmPart (A : End ℂ V) : End ℂ V := (1/2 : ℂ) • (A + A.adjoint)

omit [FiniteDimensional ℂ V] in
lemma unitary_injective {T : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖) :
    Function.Injective T := (⟨T,ht⟩ : V →ₗᵢ[ℂ] V).injective

lemma commute_adjoint_right {T A : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖)
    (hc : Commute A T) : Commute A T.adjoint := by
  let e : V →ₗᵢ[ℂ] V := ⟨T,ht⟩
  have hv : ∀ x, T.adjoint (T x) = x := by
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.adjoint_inner_right]
    exact e.inner_map_map _ _
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp (unitary_injective ht) x
  change A (T.adjoint (T y)) = T.adjoint (A (T y))
  rw [hv,show A (T y) = T (A y) from DFunLike.congr_fun hc.eq _,hv]

lemma commute_adjoint_left {T A : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖)
    (hc : Commute A T) : Commute A.adjoint T := by
  rw [← LinearMap.star_eq_adjoint,commute_star_comm,LinearMap.star_eq_adjoint]
  exact commute_adjoint_right ht hc

lemma symmPart_symm (A : End ℂ V) : (symmPart A).IsSymmetric := by
  intro x y
  simp only [symmPart,LinearMap.smul_apply,LinearMap.add_apply,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  have hh : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]
  simp [add_comm,hh]

lemma symmPart_commute {T A : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖)
    (hc : Commute A T) : Commute (symmPart A) T := by
  change symmPart A * T = T * symmPart A
  rw [symmPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hc.eq,
    (commute_adjoint_left ht hc).eq]

lemma hs2_adjoint (A : End ℂ V) : hs2 A.adjoint = hs2 A := by
  rw [hs2,hs2,LinearMap.adjoint_adjoint,tr_comm]

lemma hs2_symmPart (A : End ℂ V) : hs2 (symmPart A) ≤ hs2 A := by
  let b := stdOrthonormalBasis ℂ V
  suffices 2 * hs2 (symmPart A) ≤ hs2 A + hs2 A.adjoint by
    rw [hs2_adjoint] at this
    linarith
  rw [hs2_basis _ rfl b.orthonormal,hs2_basis A rfl b.orthonormal,
    hs2_basis A.adjoint rfl b.orthonormal,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [symmPart,LinearMap.smul_apply,LinearMap.add_apply,norm_smul]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A (b i)) (A.adjoint (b i))) 2
  norm_num
  nlinarith [sq_nonneg (‖A (b i)‖ - ‖A.adjoint (b i)‖)]

lemma Gap.projection [Fintype ι] (hu : ∀ a x, ‖U a x‖ = ‖x‖) {κ : ℝ} (hk : 0 < κ)
    (h : Gap U κ) : ProjectionGap U κ := by
  intro X
  obtain ⟨A,hA,he⟩ := h (proj X)
  refine ⟨symmPart A,symmPart_symm A,fun a => symmPart_commute (hu a) (hA a),?_⟩
  have hi : proj X - symmPart A = symmPart (proj X - A) := by
    rw [symmPart,symmPart,map_sub,adjoint_proj]
    module
  rw [hi]
  exact (mul_le_mul_of_nonneg_left (hs2_symmPart _) (by positivity)).trans he

end RankExpander
