import Arithmetic.Rank.Expansion.RankExpanderFlags
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
Gram volumes for injective maps. The logarithmic volume is additive for
compositions whose first factor is a linear equivalence. Spectral
coordinates give a sum of logarithms of lengths.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {n : ℕ}

def gram (A : V →ₗ[ℂ] W) : End ℂ V := A.adjoint.comp A

def vol (A : V →ₗ[ℂ] W) : ℝ := Real.log ‖(gram A).det‖ / 2

def potential (S : End ℂ V) (X : Submodule ℂ V) : ℝ :=
  2 * vol (S.comp X.subtype) - vol S

lemma gram_inner (A : V →ₗ[ℂ] W) (x y : V) :
    ⟪x,gram A y⟫_ℂ = ⟪A x,A y⟫_ℂ := LinearMap.adjoint_inner_right A x (A y)

lemma gram_symm (A : V →ₗ[ℂ] W) : (gram A).IsSymmetric := by
  intro x y
  rw [gram_inner]
  exact LinearMap.adjoint_inner_left A y (A x)

lemma gram_ne_zero {A : V →ₗ[ℂ] W} (ha : Function.Injective A) :
    (gram A).det ≠ 0 := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff]
  apply bot_unique
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have he : ⟪A x,A x⟫_ℂ = 0 := by rw [← gram_inner,hx,inner_zero_right]
  exact (Submodule.mem_bot ℂ).mpr (ha ((inner_self_eq_zero.mp he).trans (map_zero A).symm))

theorem vol_comp_equiv {B : W →ₗ[ℂ] E} (hb : Function.Injective B) (A : V ≃ₗ[ℂ] W) :
    vol (B.comp A.toLinearMap) = vol B + vol A.toLinearMap := by
  have he : gram (B.comp A.toLinearMap) = (gram A.toLinearMap).comp
      (A.symm.toLinearMap.comp ((gram B).comp A.toLinearMap)) := by
    ext x
    simp [gram,LinearMap.adjoint_comp]
  have hd := LinearMap.det_conj (gram B) A.symm
  rw [LinearEquiv.symm_symm] at hd
  unfold vol
  rw [he,LinearMap.det_comp,hd,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (gram_ne_zero A.injective))
      (norm_ne_zero_iff.mpr (gram_ne_zero hb))]
  ring

lemma vol_subtype (X : Submodule ℂ V) (A : W →ₗ[ℂ] X) :
    vol (X.subtype.comp A) = vol A := by
  have he : gram (X.subtype.comp A) = gram A := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [gram_inner,gram_inner]
    rfl
  rw [vol,he]
  rfl

theorem potential_mul {S T : End ℂ V} (hs : Function.Injective S)
    (ht : Function.Injective T) (X : Submodule ℂ V) :
    potential (T * S) X = potential S X + potential T (X.map S) := by
  let B := (T.comp (X.map S).subtype)
  let A := X.equivMapOfInjective S hs
  have h1 := vol_comp_equiv (B := B) (ht.comp (X.map S).subtype_injective) A
  have h2 := vol_subtype (X.map S) A.toLinearMap
  have h3 := vol_comp_equiv ht (LinearEquiv.ofBijective S
    ⟨hs,LinearMap.injective_iff_surjective.mp hs⟩)
  change vol ((T * S).comp X.subtype) = vol B + vol A.toLinearMap at h1
  change vol (S.comp X.subtype) = vol A.toLinearMap at h2
  change vol (T * S) = vol T + vol S at h3
  unfold potential
  rw [h1,h2,h3]
  dsimp only [B]
  ring

lemma potential_one (X : Submodule ℂ V) : potential 1 X = 0 := by
  have h := potential_mul (S := 1) (T := 1) (fun _ _ hx => hx) (fun _ _ hx => hx) X
  simpa only [one_mul,show X.map (1 : End ℂ V) = X from Submodule.map_id X,
    left_eq_add] using h

def Diagonal (A : V →ₗ[ℂ] W) (b : Fin n → V) : Prop :=
  ∀ i, gram A (b i) = ((‖A (b i)‖ ^ 2 : ℝ) : ℂ) • b i

lemma eig_length {A : V →ₗ[ℂ] W} {e : V} (he : ‖e‖ = 1) {x : ℝ}
    (h : gram A e = (x : ℂ) • e) : ‖A e‖ ^ 2 = x := by
  have hh := gram_inner A e e
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,he,
    inner_self_eq_norm_sq_to_K] at hh
  simpa [← Complex.ofReal_pow] using congrArg Complex.re hh.symm

lemma singular_basis (A : V →ₗ[ℂ] W) (hn : finrank ℂ V = n) :
    ∃ b : Fin n → V, Orthonormal ℂ b ∧ Diagonal A b ∧ Antitone (fun i => ‖A (b i)‖) := by
  let h := gram_symm A
  let b := h.eigenvectorBasis hn
  have he : ∀ i, ‖A (b i)‖ ^ 2 = h.eigenvalues hn i :=
    fun i => eig_length (b.norm_eq_one i) (h.apply_eigenvectorBasis hn i)
  refine ⟨b,b.orthonormal,?_,?_⟩
  · intro i
    rw [he i]
    exact h.apply_eigenvectorBasis hn i
  · intro i j hij
    have hh := h.eigenvalues_antitone hn hij
    rw [← he,← he] at hh
    exact le_of_sq_le_sq hh (norm_nonneg _)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma lengths_pos {A : V →ₗ[ℂ] W} {b : Fin n → V}
    (ha : Function.Injective A) (hb : Orthonormal ℂ b) (i : Fin n) :
    0 < ‖A (b i)‖ :=
  norm_pos_iff.mpr (fun hz => hb.ne_zero i (ha (hz.trans (map_zero A).symm)))

lemma vol_eq_sum {A : V →ₗ[ℂ] W} {b : Fin n → V}
    (ha : Function.Injective A) (hn : finrank ℂ V = n)
    (hb : Orthonormal ℂ b) (hd : Diagonal A b) :
    vol A = ∑ i, Real.log ‖A (b i)‖ := by
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb.linearIndependent,Fintype.card_fin,hn]
  let c := OrthonormalBasis.mk hb ht
  have hc : (c : Fin n → V) = b := OrthonormalBasis.coe_mk _ _
  have hm : LinearMap.toMatrix c.toBasis c.toBasis (gram A) =
      Matrix.diagonal (fun i => ((‖A (b i)‖ ^ 2 : ℝ) : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply,c.coe_toBasis,c.coe_toBasis_repr_apply,
      c.repr_apply_apply,hc,hd j,inner_smul_right,orthonormal_iff_ite.mp hb,
      Matrix.diagonal_apply]
    split <;> simp_all
  rw [vol,← LinearMap.det_toMatrix c.toBasis,hm,Matrix.det_diagonal,norm_prod]
  simp only [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.log_prod _ _ (fun i _ => pow_ne_zero 2 (lengths_pos ha hb i).ne')]
  simp_rw [Real.log_pow]
  rw [← mul_sum]
  norm_num

end RankExpander
