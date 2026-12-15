import Arithmetic.Rank.Expansion.RankExpanderFinal

/-!
Leakage inequalities for a balanced tuple of Kraus operators. We work
with a common mass m, so a unitary tuple has mass equal to its size and
a doubly stochastic tuple has mass one.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

lemma adjoint_mul (A B : End ℂ V) :
    (A * B).adjoint = B.adjoint * A.adjoint := LinearMap.adjoint_comp _ _

lemma hs2_nonneg (A : End ℂ V) : 0 ≤ hs2 A := by
  rw [hs2_orthobasis _ (stdOrthonormalBasis ℂ V)]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma hs2_zero_iff (A : End ℂ V) : hs2 A = 0 ↔ A = 0 := by
  let b := stdOrthonormalBasis ℂ V
  rw [hs2_orthobasis _ b]
  constructor
  · intro h
    apply b.toBasis.ext
    intro i
    have he := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (mem_univ _)
    have hz : A (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
    exact hz
  · intro h
    simp [h]

lemma hs2_neg (A : End ℂ V) : hs2 (-A) = hs2 A := by
  rw [hs2,map_neg,neg_mul_neg,hs2]

lemma hs2_split_left (X : Submodule ℂ V) (A : End ℂ V) :
    hs2 (A - proj X * A) + hs2 (proj X * A) = hs2 A := by
  let b := stdOrthonormalBasis ℂ V
  rw [hs2_orthobasis _ b,hs2_orthobasis (proj X*A) b,hs2_orthobasis A b,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.sub_apply,Module.End.mul_apply,norm_sub_sq (𝕜 := ℂ)]
  change ‖A (b i)‖ ^ 2 - 2 * (⟪A (b i),proj X (A (b i))⟫_ℂ).re + _ + _ = _
  rw [proj_inner]
  ring

lemma hs2_split_right (X : Submodule ℂ V) (A : End ℂ V) :
    hs2 (A - A * proj X) + hs2 (A * proj X) = hs2 A := by
  rw [← hs2_adjoint (A - A * proj X),← hs2_adjoint (A * proj X),
    map_sub,adjoint_mul,adjoint_proj,hs2_split_left,hs2_adjoint]

lemma hs2_comm_proj (X : Submodule ℂ V) (A : End ℂ V) :
    hs2 (A * proj X - proj X * A) + 2 * hs2 (proj X * A * proj X) =
      hs2 (A * proj X) + hs2 (proj X * A) := by
  have h1 := hs2_split_right X (A * proj X - proj X * A)
  have h2 := hs2_split_left X (A * proj X)
  have h3 := hs2_split_right X (proj X * A)
  rw [sub_mul,mul_assoc A,proj_sq,
    show A * proj X - proj X * A - (A * proj X - proj X * A * proj X) =
      -(proj X * A - proj X * A * proj X) by abel,hs2_neg] at h1
  rw [← mul_assoc] at h2
  linarith

lemma hs2_containment (X Y : Submodule ℂ V) (hxy : X ≤ Y)
    (A : End ℂ V) (ha : ∀ x ∈ X, A x ∈ Y) :
    hs2 (A * proj X) + hs2 (proj X * A) ≤
      hs2 (proj Y * A) + hs2 (proj X * A * proj X) := by
  have hp : proj X * (proj Y * A) = proj X * A :=
    LinearMap.ext fun _ => proj_absorb hxy _
  have hq : proj Y * A * proj X = A * proj X :=
    LinearMap.ext fun _ => proj_fix (ha _ (proj_mem _ _))
  have h1 := hs2_split_left X (proj Y * A)
  rw [hp] at h1
  have h2 := hs2_split_left X (A * proj X)
  rw [← mul_assoc] at h2
  have h3 := hs2_split_right X (proj Y * A - proj X * A)
  have h4 := hs2_nonneg
    (proj Y * A - proj X * A - (proj Y * A - proj X * A) * proj X)
  rw [sub_mul,hq] at h3 h4
  linarith

variable [Fintype ι] {m : ℝ}

def Balanced (U : ι → End ℂ V) (m : ℝ) : Prop :=
  (∑ i, (U i).adjoint * U i) = (m : ℂ) • (1 : End ℂ V) ∧
  (∑ i, U i * (U i).adjoint) = (m : ℂ) • (1 : End ℂ V)

lemma Balanced.star (hb : Balanced U m) : Balanced (fun i => (U i).adjoint) m := by
  simpa only [Balanced,LinearMap.adjoint_adjoint] using And.intro hb.2 hb.1

lemma Balanced.sum_right (hb : Balanced U m) (A : End ℂ V) :
    (∑ i, hs2 (U i * A)) = m * hs2 A := by
  simp only [hs2,tr,adjoint_mul]
  have he : (∑ i, A.adjoint * (U i).adjoint * (U i * A)) =
      (m : ℂ) • (A.adjoint * A) := by
    simp_rw [← mul_assoc,mul_assoc A.adjoint (U _).adjoint (U _)]
    rw [← sum_mul,← mul_sum,hb.1,mul_smul_comm,mul_one,smul_mul_assoc]
  rw [← Complex.re_sum,← map_sum,he,map_smul,smul_eq_mul,Complex.mul_re]
  simp

lemma Balanced.sum_left (hb : Balanced U m) (A : End ℂ V) :
    (∑ i, hs2 (A * U i)) = m * hs2 A := by
  have h := hb.star.sum_right A.adjoint
  simpa only [← adjoint_mul,hs2_adjoint] using h

lemma hs2_proj (X : Submodule ℂ V) : hs2 (proj X) = finrank ℂ X := by
  rw [hs2,adjoint_proj,proj_sq,tr_proj]

theorem Balanced.joint (hb : Balanced U m) (X Y : Submodule ℂ V) (hxy : X ≤ Y)
    (hu : ∀ i x, x ∈ X → U i x ∈ Y) :
    energy U (proj X) + 2*m*(finrank ℂ X : ℝ) ≤ 2*m*(finrank ℂ Y : ℝ) := by
  have h1 := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => hs2_comm_proj X (U i))
  have h2 := sum_le_sum (s := univ) (fun i _ => hs2_containment X Y hxy (U i) (hu i))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,hb.sum_right,hb.sum_left,hs2_proj] at h1
  rw [sum_add_distrib,sum_add_distrib,hb.sum_right,hb.sum_left,hb.sum_left,hs2_proj,hs2_proj] at h2
  unfold energy
  linarith

end RankExpander
