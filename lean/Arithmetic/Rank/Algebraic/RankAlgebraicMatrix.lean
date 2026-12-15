import Arithmetic.Rank.Algebraic.RankAlgebraicPositive
import Arithmetic.Rank.Algebraic.RankAlgebraicLattice

/-!
Integer matrices with exact prescribed eigenvector and small absolute
error from a rank-one matrix. No spectral decomposition is used.
-/
namespace RankAlgebraic
noncomputable section

structure Recurrence (ι : Type*) [Fintype ι] where
  M : ι → ι → ℕ
  v : ι → ℝ
  w : ι → ℝ
  beta : ℝ
  positive : ∀ i j, 0 < M i j
  sum : ∑ i, v i = 1
  pos : ∀ i, 0 < v i
  eigen : ∀ i, ∑ j, (M i j:ℝ) * v j = beta*v i
  near : ∀ i j, |(M i j:ℝ) - v i*w j| ≤ 1/(4*Fintype.card ι)

namespace Dual
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (s : Dual K ι) (σ : K →ₐ[ℚ] ℝ)

def coeff (p : ι × ι) (k : ι) := Algebra.trace ℚ K (s.b p.1*s.d p.2*s.d k)

theorem real_coeff (p : ι × ι) :
    ∑ k, σ (s.b k) * (s.coeff p k:ℝ) = σ (s.b p.1) * σ (s.d p.2) := by
  simpa only [map_sum,map_mul,tr,map_ratCast,coeff,mul_comm] using
    congrArg σ (s.expand (s.b p.1*s.d p.2))

theorem coeff_eigen (u : ι → ℤ) (w : ι × ι → ℕ)
    (h : ∀ p, (w p:ℚ) = ∑ k, (u k:ℚ)*s.coeff p k)
    (i : ι) :
    ∑ j, (w (i,j):K)*s.b j = (∑ k, (u k:K)*s.d k)*s.b i := by
  have he (p : ι × ι) : (w p:K) = ∑ k, (u k:K)*tr (s.b p.1*s.d p.2*s.d k) := by
    simpa [coeff,tr] using congrArg (fun a : ℚ => (a:K)) (h p)
  simp only [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc
    _ = (u k:K) * ∑ j, tr (s.d k*s.b i*s.d j)*s.b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_assoc,show s.b i * s.d j * s.d k = s.d k * s.b i * s.d j by ac_rfl]
    _ = _ := by rw [s.expand,mul_assoc]

theorem matrix [Nonempty ι] (hs : s.Positive σ) :
    ∃ S : Recurrence ι, ∀ i, S.v i = σ (s.b i) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos (α := ι))
  obtain ⟨m,u,w,hw⟩ := approximate_family s.coeff (fun i => σ (s.b i))
    (fun p => σ (s.b p.1)*σ (s.d p.2)) (s.real_coeff σ)
    (fun p => mul_pos (hs.b_pos _) (hs.d_pos _))
    (by positivity : (0:ℝ) < 1/(4*Fintype.card ι))
  let S : Recurrence ι := {
    M := fun i j => w (i,j)
    v := fun i => σ (s.b i)
    w := fun j => m*σ (s.d j)
    beta := σ (∑ k, (u k:K)*s.d k)
    positive := fun i j => (hw (i,j)).1
    sum := by rw [← map_sum,hs.sum,map_one]
    pos := hs.b_pos
    eigen := by
      intro i
      simpa only [map_sum,map_mul,map_natCast] using
        congrArg σ (s.coeff_eigen u w (fun p => (hw p).2.1) i)
    near := by
      intro i j
      rw [mul_left_comm]
      exact (hw (i,j)).2.2
  }
  exact ⟨S,fun _ => rfl⟩

end Dual
end
end RankAlgebraic
