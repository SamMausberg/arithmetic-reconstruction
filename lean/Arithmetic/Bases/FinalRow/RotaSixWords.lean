import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

import Arithmetic.Bases.FinalRow.RotaSixHash
import Mathlib.Tactic.FinCases

/-! Word signs for the six-coordinate determinant expansion. -/
open Matrix Function
namespace Rota.Six
abbrev Mat (K : Type*) := Matrix I I K
abbrev Vec (K : Type*) := I → K
abbrev Perm := Equiv.Perm I

variable {K : Type*} [Field K]

def coord (j : I) : Vec K := fun i ↦ if i = j then 1 else 0

def column (X : Mat K) (j : I) : Vec K := fun i ↦ X i j


def signFactor (a b : I) : ℤ := if a = b then 0 else if a < b then 1 else -1

def wordSign (w : Word) : ℤ :=
  signFactor (w 0) (w 1) *
  signFactor (w 0) (w 2) * signFactor (w 1) (w 2) *
  signFactor (w 0) (w 3) * signFactor (w 1) (w 3) * signFactor (w 2) (w 3) *
  signFactor (w 0) (w 4) * signFactor (w 1) (w 4) * signFactor (w 2) (w 4) * signFactor (w 3) (w 4) *
  signFactor (w 0) (w 5) * signFactor (w 1) (w 5) * signFactor (w 2) (w 5) * signFactor (w 3) (w 5) * signFactor (w 4) (w 5)

lemma wordSign_product (w : Word) :
    wordSign w = ∏ j, ∏ i ∈ Finset.Iio j, signFactor (w i) (w j) := by
  have h0 : Finset.Iio (0 : I) = ∅ := by decide
  have h1 : Finset.Iio (1 : I) = {0} := by decide
  have h2 : Finset.Iio (2 : I) = {0,1} := by decide
  have h3 : Finset.Iio (3 : I) = {0,1,2} := by decide
  have h4 : Finset.Iio (4 : I) = {0,1,2,3} := by decide
  have h5 : Finset.Iio (5 : I) = {0,1,2,3,4} := by decide
  rw [Fin.prod_univ_six,h0,h1,h2,h3,h4,h5,wordSign]
  simp +decide
  ring

theorem wordSign_perm (p : Perm) : wordSign p = (Equiv.Perm.sign p : ℤ) := by
  rw [wordSign_product,Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod]
  refine Finset.prod_congr rfl (fun j _ ↦ Finset.prod_congr rfl (fun i hi ↦ ?_))
  have hne := p.injective.ne (Finset.mem_Iio.mp hi).ne
  by_cases h : p i < p j <;> simp [signFactor,hne,h]

lemma wordSign_rep {w : I → I} {i j : I} (hi : i < j) (he : w i = w j) :
    wordSign w = 0 := by
  rw [wordSign_product]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hi) ?_
  simp [signFactor,he]


theorem det_coord_rows (w : I → I) :
    (Matrix.of (fun i ↦ (coord (w i) : Vec K))).det = (wordSign w : K) := by
  by_cases hi : Injective w
  · let p := Equiv.ofBijective w (hi.bijective_of_nat_card_le (le_refl _))
    have he : Matrix.of (fun i ↦ (coord (w i) : Vec K)) =
        (1 : Mat K).submatrix p id := by
      ext i j
      rw [Matrix.submatrix_apply,Matrix.one_apply,Matrix.of_apply,coord]
      change (if j = w i then _ else _) = (if w i = j then _ else _)
      simp only [eq_comm (a := j) (b := w i)]
    have hp : wordSign w = (Equiv.Perm.sign p : ℤ) := wordSign_perm p
    rw [he,Matrix.det_permute,Matrix.det_one,mul_one,hp]
  obtain ⟨i,j,he,hne⟩ := not_injective_iff.mp hi
  have hh : wordSign w = 0 := hne.lt_or_gt.elim
    (fun h ↦ wordSign_rep h he) (fun h ↦ wordSign_rep h he.symm)
  rw [hh,Int.cast_zero]
  exact Matrix.det_zero_of_row_eq hne (congrArg coord he)


lemma Bits.different_iff (f : I → ℕ) : Bits.different f = true ↔ Injective f := by
  simp only [Bits.different, Bool.and_eq_true, bne_iff_ne]
  constructor
  · intro h i j
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩,h₁₂⟩,h₁₃⟩,h₁₄⟩,h₁₅⟩
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | (intro he; exfalso; first | revert he; assumption | apply absurd he; apply Ne.symm; assumption)
  · intro h
    repeat' first | apply And.intro | exact h.ne (by decide)

lemma digit {i j : I} {m n : ℕ} (h : i.val + 6*m = j.val + 6*n) : i = j ∧ m = n := by
  have he : m = n := by
    rcases lt_trichotomy m n with hn|hn|hn <;> omega
  exact ⟨Fin.ext (by omega), he⟩

lemma Bits.word_inj : Function.Injective Bits.word := by
  intro x y h
  unfold Bits.word at h
  obtain ⟨h0,h⟩ := digit h
  obtain ⟨h1,h⟩ := digit h
  obtain ⟨h2,h⟩ := digit h
  obtain ⟨h3,h⟩ := digit h
  obtain ⟨h4,h⟩ := digit h
  have h5 := Fin.ext h
  funext i
  fin_cases i <;> assumption

lemma Bits.raw_inj {a b : ℕ} {i j k l : I} (h : Bits.raw a i j = Bits.raw b k l) :
    a = b ∧ i = k ∧ j = l := by
  unfold Bits.raw at h
  rw [add_comm, add_comm _ l.val, mul_comm _ 6, mul_comm (b * 6 + k.val) 6] at h
  obtain ⟨hj,h⟩ := digit h
  rw [add_comm, add_comm _ k.val, mul_comm _ 6, mul_comm b 6] at h
  exact ⟨(digit h).2,(digit h).1,hj⟩

end Rota.Six
