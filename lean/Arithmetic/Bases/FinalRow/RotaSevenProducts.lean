import Arithmetic.Bases.FinalRow.RotaSevenCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Vanishing on all six pairings equates the three products of
each parity. An invertible triple then has every entry nonzero. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable {A B C : Mat K} {p q : Perm} {i j k : Tri}

lemma Bad.cyclic (h : Bad A 1) (p : Perm) :
    A (p 0) 2 * A (p 1) 0 * A (p 2) 1 = A (p 0) 1 * A (p 1) 2 * A (p 2) 0 := by
  have he := h p (Equiv.refl _)
  rw [Matrix.det_fin_three] at he
  simp [normals,cross_apply,Matrix.one_apply] at he
  linear_combination he

def cycle : Perm := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

structure EqualTerms (A : Mat K) : Prop where
  pos₁ : A 0 2 * A 1 0 * A 2 1 = A 0 1 * A 1 2 * A 2 0
  pos₂ : A 0 1 * A 1 2 * A 2 0 = A 0 0 * A 1 1 * A 2 2
  neg₁ : A 0 2 * A 1 1 * A 2 0 = A 0 1 * A 1 0 * A 2 2
  neg₂ : A 0 0 * A 1 2 * A 2 1 = A 0 2 * A 1 1 * A 2 0

theorem Bad.parity (h : Bad A 1) : EqualTerms A := by
  refine ⟨h.cyclic (Equiv.refl _),?_,?_,?_⟩
  · have e : A 1 2 * A 2 0 * A 0 1 = A 1 1 * A 2 2 * A 0 0 := h.cyclic cycle
    linear_combination e
  · have e : A 0 2 * A 2 0 * A 1 1 = A 0 1 * A 2 2 * A 1 0 := h.cyclic (Equiv.swap 1 2)
    linear_combination e
  have e : A 1 2 * A 0 0 * A 2 1 = A 1 1 * A 0 2 * A 2 0 := h.cyclic (Equiv.swap 0 1)
  linear_combination e

lemma EqualTerms.first (h : EqualTerms A) (ha : A.det ≠ 0) (i : Tri) : A 0 i ≠ 0 := by
  have he : A 0 1 * A 1 2 * A 2 0 ≠ 0 ∨ A 0 2 * A 1 1 * A 2 0 ≠ 0 := by
    by_contra! hn
    apply ha
    rw [det_fin_three,← h.pos₂,← h.neg₁,h.neg₂,h.pos₁,hn.1,hn.2]
    simp
  rcases he with he | he
  · have h0 := h.pos₂.symm.trans_ne he
    have h2 := h.pos₁.trans_ne he
    fin_cases i
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul h0)
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul he)
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h2)
  have h0 := h.neg₂.trans_ne he
  have h1 := h.neg₁.symm.trans_ne he
  fin_cases i
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  exact left_ne_zero_of_mul (left_ne_zero_of_mul he)

lemma Bad.full (h : Bad A 1) (ha : A.det ≠ 0) (i j : Tri) : A i j ≠ 0 := by
  have he := (h.perm (Equiv.swap 0 i)).parity.first (det_rows ha _) j
  simpa only [Matrix.submatrix_apply,Equiv.swap_apply_left,id_eq] using he

theorem Bad.mixed (h : Bad A B) (ha : A.det ≠ 0) (hb : B.det ≠ 0) (i j : Tri) :
    (A * B⁻¹) i j ≠ 0 :=
  (h.axes hb).full (by rw [det_mul]; exact mul_ne_zero ha (inv_det hb)) i j

end Rota.Seven
