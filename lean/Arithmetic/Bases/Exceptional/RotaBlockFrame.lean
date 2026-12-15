import Arithmetic.Bases.Exceptional.RotaBlockColor

/-!
# Arbitrary projective representatives

If all columns of an invertible array lie on a given projective frame,
one can systematically select a column on each of the prescribed axes.
-/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

variable {E U X : Sq I K}

def Copies (E U : Sq I K) : Prop :=
  U.det ≠ 0 ∧ ∀ i, ∃ (j : I) (c : K), c ≠ 0 ∧ Uᵀ i = c • Eᵀ j

theorem normal_det (he : E.det ≠ 0) (hx : X.det ≠ 0) : (E⁻¹ * X).det ≠ 0 := by
  have h := congrArg Matrix.det (E.nonsing_inv_mul (isUnit_iff_ne_zero.mpr he))
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [Matrix.det_mul]
  exact mul_ne_zero (left_ne_zero_of_mul (h.symm ▸ one_ne_zero)) hx

theorem Copies.permute (h : Copies E U) (he : E.det ≠ 0) :
    ∃ p : Equiv.Perm I, ∀ i, ∃ c : K, c ≠ 0 ∧ Uᵀ (p i) = c • Eᵀ i := by
  obtain ⟨p,hp⟩ := entry_perm _ (normal_det he h.1)
  refine ⟨p,?_⟩
  intro i
  obtain ⟨j,c,hc,hj⟩ := h.2 (p i)
  refine ⟨c,hc,?_⟩
  suffices i = j by rw [hj,this]
  by_contra hij
  apply hp i
  change ((E⁻¹).mulVec (Uᵀ (p i))) i = 0
  rw [hj,Matrix.mulVec_smul]
  change c * (E⁻¹ * E) i j = 0
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),Matrix.one_apply_ne hij,mul_zero]

lemma normal_eval (he : E.det ≠ 0) (X : Sq I K) (i : I) (v : I → K) :
    evalCol (E⁻¹ * X) i (Eᵀ.mulVec v) = evalCol X i v := by
  change ((E⁻¹ * X)ᵀ.mulVec (Eᵀ.mulVec v)) i = (Xᵀ.mulVec v) i
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he),Matrix.one_mul]

lemma det_kernel (h : X.det ≠ 0) {v : I → K} (hv : ∀ i, X i ⬝ᵥ v = 0) : v = 0 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det X).mpr
    (isUnit_iff_ne_zero.mpr h))
  rw [Matrix.mulVec_zero]
  exact funext hv

lemma kernel_independent (V : P → I → K) (hc : Fintype.card P = Fintype.card I)
    (h : ∀ v : I → K, (∀ a, V a ⬝ᵥ v = 0) → v = 0) : LinearIndependent K V := by
  let e : I ≃ P := Fintype.equivOfCardEq hc.symm
  let A : Sq I K := Matrix.of (V ∘ e)
  have hi : Function.Injective A.mulVec := by
    intro v w he
    apply sub_eq_zero.mp
    apply h
    intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    change (A.mulVec (v-w)) i = 0
    rw [Matrix.mulVec_sub,he,sub_self,Pi.zero_apply]
  have hb : LinearIndependent K A.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hi)
  convert hb.comp e.symm e.symm.injective using 1
  funext a
  change V a = V (e (e.symm a))
  rw [e.apply_symm_apply]

end Rota.Block
