import Arithmetic.Bases.FinalRow.RotaSevenCross

/-! Complementary row and column restrictions, including the dual minor. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

open Block
variable {J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma pivot {M N : Sq (I ⊕ J) K} (h : N*M = 1) :
    (N.submatrix Sum.inl Sum.inl).det ≠ 0 ↔ (M.submatrix Sum.inr Sum.inr).det ≠ 0 := by
  let P : Sq (I ⊕ J) K := fromBlocks 1 (M.submatrix Sum.inl Sum.inr) 0
    (M.submatrix Sum.inr Sum.inr)
  have hl (i : I ⊕ J) (j : I) : P i (.inl j) = (1 : Sq (I ⊕ J) K) i (.inl j) := by
    cases i <;> simp [P,Matrix.one_apply]
  have hr (i : I ⊕ J) (j : J) : P i (.inr j) = M i (.inr j) := by
    cases i <;> rfl
  have he : N*P = fromBlocks (N.submatrix Sum.inl Sum.inl) 0
      (N.submatrix Sum.inr Sum.inl) 1 := by
    ext i j
    cases j with
    | inl j =>
      have hh : (N*P) i (.inl j) = (N*1) i (.inl j) := by simp only [Matrix.mul_apply,hl]
      rw [hh,Matrix.mul_one]
      cases i <;> rfl
    | inr j =>
      have hh : (N*P) i (.inr j) = (N*M) i (.inr j) := by simp only [Matrix.mul_apply,hr]
      rw [hh,h]
      cases i <;> simp [Matrix.one_apply]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,det_fromBlocks_zero₁₂,Matrix.det_one,mul_one] at hd
  have hn := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hn
  have hne : N.det ≠ 0 := left_ne_zero_of_mul (hn.trans_ne one_ne_zero)
  rw [← hd,show P.det = _ from Matrix.det_fromBlocks_zero₂₁ _ _ _,det_one,one_mul]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero hne⟩

abbrev Quad := Fin 4
abbrev Both := Tri ⊕ Quad
abbrev Order := Both ≃ Idx
abbrev Big (K : Type*) := Sq Idx K

def pick (e : Order) : Tri → Idx := e ∘ Sum.inl

lemma extend {s : Tri → Idx} (h : Function.Injective s) : ∃ e : Order, pick e = s := by
  let a := Equiv.ofInjective s h
  have he := Fintype.card_congr (Equiv.Set.sumCompl (Set.range s))
  rw [Fintype.card_sum,← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin] at he
  let b : Quad ≃ ↥((Set.range s)ᶜ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.Set.sumCompl _),rfl⟩

def first (X : Big K) (e f : Order) := X.submatrix (pick e) (pick f)
def last (X : Big K) (e f : Order) := X.submatrix (e ∘ Sum.inr) (f ∘ Sum.inr)
def change (X : Big K) (e : Order) := X.submatrix e e

theorem complement {X : Big K} (hx : X.det ≠ 0) (e f : Order) :
    (first X⁻¹ f e).det ≠ 0 ↔ (last X e f).det ≠ 0 := by
  have hm : (X⁻¹).submatrix f e * X.submatrix e f = 1 := by
    rw [Matrix.submatrix_mul_equiv,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)]
    ext i j
    simp [Matrix.one_apply]
  exact pivot hm

lemma initial (X : Big K) (hx : X.det ≠ 0) (e : Order) :
    ∃ f : Order, (first X e f).det ≠ 0 ∧ (last X e f).det ≠ 0 := by
  obtain ⟨p,hp,hq⟩ := complementary (change X e) (by rwa [change,det_submatrix_equiv_self])
  exact ⟨p.trans e,hp,hq⟩

end Rota.Seven
