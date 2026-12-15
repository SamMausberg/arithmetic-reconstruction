import Arithmetic.Rank.Expansion.RankExpanderProjection

/-!
Contract an invariant space by a scalar. The full logarithmic volume is
exact. On a test subspace the loss is bounded below by its overlap with
the invariant space, up to a quadratic term.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {t : ℝ}

def shrink (Y : Submodule ℂ V) (t : ℝ) : End ℂ V := 1 - (t : ℂ) • proj Y

lemma shrink_apply (Y : Submodule ℂ V) (t : ℝ) (x : V) :
    shrink Y t x = x - (t : ℂ) • proj Y x := rfl

lemma shrink_symm (Y : Submodule ℂ V) (t : ℝ) : (shrink Y t).IsSymmetric := by
  intro x y
  rw [shrink_apply,shrink_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,proj_symm Y x y]

lemma shrink_norm (Y : Submodule ℂ V) (ht : 0 < t) (x : V) :
    ‖shrink Y t x‖ ^ 2 = ‖x‖ ^ 2 - (2*t - t^2) * ‖proj Y x‖ ^ 2 := by
  rw [shrink_apply,norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  change ‖x‖ ^ 2 - 2 * ((t : ℂ) * ⟪x,proj Y x⟫_ℂ).re + _ = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,proj_inner]
  ring

lemma shrink_bound (Y : Submodule ℂ V) (ht : 0 < t) (ht' : t < 1) (x : V) :
    (1-t) * ‖x‖ ≤ ‖shrink Y t x‖ ∧ ‖shrink Y t x‖ ≤ ‖x‖ := by
  have hp : 0 ≤ 2*t - t^2 := by nlinarith
  have hh : ‖proj Y x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [proj_le Y x,norm_nonneg (proj Y x)]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [shrink_norm Y ht]
    nlinarith only [mul_le_mul_of_nonneg_left hh hp]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [shrink_norm Y ht]
    exact sub_le_self _ (mul_nonneg hp (sq_nonneg _))

lemma shrink_injective (Y : Submodule ℂ V) (ht : 0 < t) (ht' : t < 1) :
    Function.Injective (shrink Y t) := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h := (shrink_bound Y ht ht' x).1
  rw [hx,norm_zero] at h
  exact (Submodule.mem_bot ℂ).mpr (by
    by_contra hn
    exact h.not_gt (mul_pos (sub_pos.mpr ht') (norm_pos_iff.mpr hn)))

lemma shrink_central {U : ι → End ℂ V} {Y : Submodule ℂ V} (h : Stable U Y) (t : ℝ) :
    Central U (shrink Y t) := by
  have aux : ∀ A : End ℂ V, Commute (proj Y) A → Commute (shrink Y t) A := by
    intro A hA
    change (1 - (t : ℂ) • proj Y) * A = A * (1 - (t : ℂ) • proj Y)
    rw [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hA.eq]
  exact fun a => ⟨aux _ (h.central a).1,aux _ (h.central a).2⟩

lemma log_shrink_cost (ht' : t < 1) :
    -Real.log (1-t) ≤ t/(1-t) := by
  have hn := (sub_pos.mpr ht').ne'
  have he : 1 - (1-t)⁻¹ = -(t/(1-t)) := by field_simp; ring
  have h := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr ht')
  rw [he] at h
  linarith

lemma scale_shrink {U : ι → End ℂ V} {Y : Submodule ℂ V} (h : Stable U Y)
    (ht : 0 < t) (ht' : t < 1) : Scale U (t/(1-t)) (shrink Y t) := by
  refine ⟨(div_pos ht (sub_pos.mpr ht')).le,shrink_injective Y ht ht',
    shrink_central h t,fun x => (shrink_bound Y ht ht' x).2,?_⟩
  intro x hx
  have hx' := norm_pos_iff.mpr hx
  have h1 := Real.log_le_log (mul_pos (sub_pos.mpr ht') hx') (shrink_bound Y ht ht' x).1
  rw [Real.log_mul (sub_pos.mpr ht').ne' hx'.ne'] at h1
  linarith [log_shrink_cost ht']

lemma gram_symmetric_eigen {A : End ℂ V} (ha : A.IsSymmetric) {x : V} (hx : ‖x‖ = 1)
    {a : ℝ} (hp : 0 ≤ a) (he : A x = (a : ℂ) • x) :
    gram A x = ((‖A x‖ ^ 2 : ℝ) : ℂ) • x := by
  rw [gram,ha.adjoint_eq,LinearMap.comp_apply,he,map_smul,he,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg hp,hx,mul_one,smul_smul,Complex.ofReal_pow,
    pow_two]

lemma vol_shrink (Y : Submodule ℂ V) (ht : 0 < t) (ht' : t < 1) :
    vol (shrink Y t) = Real.log (1-t) * finrank ℂ Y := by
  let h := proj_symm Y
  let b := h.eigenvectorBasis rfl
  have he : ∀ i, proj Y (b i) = 0 ∨ proj Y (b i) = b i := by
    intro i
    have hi : proj Y (b i) = (h.eigenvalues rfl i : ℂ) • b i :=
      h.apply_eigenvectorBasis rfl i
    by_cases hz : (h.eigenvalues rfl i : ℂ) = 0
    · left
      rw [hi,hz,zero_smul]
    · right
      apply proj_fix
      rw [← Y.smul_mem_iff hz,← hi]
      exact proj_mem _ _
  have ha : ∀ i, proj Y (b i) = 0 → shrink Y t (b i) = ((1:ℝ):ℂ) • b i := by
    intro i hi
    simp [shrink_apply,hi]
  have hc : ∀ i, proj Y (b i) = b i → shrink Y t (b i) = ((1-t : ℝ):ℂ) • b i := by
    intro i hi
    rw [shrink_apply,hi,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  have hd : Diagonal (shrink Y t) b := by
    intro i
    rcases he i with hi|hi
    · exact gram_symmetric_eigen (shrink_symm _ _) (b.norm_eq_one i) zero_le_one (ha i hi)
    · exact gram_symmetric_eigen (shrink_symm _ _) (b.norm_eq_one i) (sub_nonneg.mpr ht'.le)
        (hc i hi)
  rw [vol_eq_sum (shrink_injective Y ht ht') rfl b.orthonormal hd,
    ← proj_sum Y rfl b.orthonormal,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases he i with hi|hi
  · simp [ha i hi,hi,b.norm_eq_one]
  · rw [hc i hi,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht'.le),hi]
    simp [b.norm_eq_one]

lemma vol_shrink_on (X Y : Submodule ℂ V) (ht : 0 < t) (ht' : t < 1) :
    2 * vol ((shrink Y t).comp X.subtype) ≤ -(2*t - t^2) * overlap X Y := by
  let A := (shrink Y t).comp X.subtype
  have hi : Function.Injective A := (shrink_injective Y ht ht').comp X.subtype_injective
  obtain ⟨q,hq,hd,_⟩ := singular_basis A rfl
  rw [vol_eq_sum hi rfl hq hd,← overlap_sum X Y rfl hq,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have h := Real.log_le_sub_one_of_pos (pow_pos (lengths_pos hi hq i) 2)
  rw [Real.log_pow] at h
  have he : ‖A (q i)‖ ^ 2 = 1 - (2*t-t^2)*‖proj Y (q i : V)‖^2 := by
    rw [show A (q i) = shrink Y t (q i : V) from rfl,shrink_norm Y ht,
      show ‖(q i : V)‖ = 1 from hq.norm_eq_one i,one_pow]
  rw [he] at h
  norm_num at h
  linarith

end RankExpander
