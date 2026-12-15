import Arithmetic.Bases.FinalRow.RotaSixPartial

/-! Determinants of unordered sets of quadratic rows. -/
open Matrix Finset
noncomputable section
namespace Rota.Six
open Bits

theorem pair_same (i j k l : I) : edge i j = edge k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  revert i j k l
  decide +kernel


theorem mask_mem (f : I → ℕ) (k : ℕ) : (mask f).testBit k = true ↔ ∃ i, f i = k := by
  simp only [mask, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    exact ⟨5, h⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inr hi))))
  · exact (Or.inl (Or.inl (Or.inr hi)))
  · exact (Or.inl (Or.inr hi))
  · exact (Or.inr hi)

variable {K : Type*} [Field K]

theorem unit_one (h2 : (2 : K) = 0) (u : ℤˣ) : ((u : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or u with h | h
  · simp [h]
  simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_eq_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h2; exact h2)

def quad (X : Mat K) (u x : Word) : Mat K := Matrix.of fun i j ↦ X (u i) j * X (x i) j

theorem quad_row (X : Mat K) {u x v y : Word} {i j : I}
    (he : pairWord u x i = pairWord v y j) : quad X u x i = quad X v y j := by
  funext k
  rcases pair_same _ _ _ _ he with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [quad, h, h']
  simp [quad, h, h', mul_comm]


theorem det_match (h2 : (2 : K) = 0) {X : Mat K} {u x v y : Word}
    (hn : (quad X u x).det ≠ 0) (hm : mask (pairWord u x) = mask (pairWord v y)) :
    (quad X u x).det = (quad X v y).det := by
  have h (i : I) : ∃ j, pairWord v y j = pairWord u x i := by
    rw [← mask_mem, ← hm, mask_mem]
    exact ⟨i, rfl⟩
  choose p hp using h
  have hr (i : I) : quad X u x i = quad X v y (p i) := quad_row X (hp i).symm
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hne
    exact hn (Matrix.det_zero_of_row_eq hne (by rw [hr, hr, hij]))
  let r : Perm := Equiv.ofBijective p (hi.bijective_of_nat_card_le (le_refl _))
  have hq : quad X u x = (quad X v y).submatrix r id := by
    ext i j
    exact congrFun (hr i) j
  rw [hq, Matrix.det_permute, unit_one h2, one_mul]

theorem det_same (h2 : (2 : K) = 0) (X : Mat K) {u x v y : Word} (he : mask (pairWord u x) = mask (pairWord v y)) :
    (quad X u x).det = (quad X v y).det := by
  by_cases hn : (quad X u x).det = 0
  · by_cases hn' : (quad X v y).det = 0
    · exact hn.trans hn'.symm
    exact (det_match h2 hn' he.symm).symm
  exact det_match h2 hn he

def square (h2 : (2 : K) = 0) : K →+* K where
  toFun x := x^2
  map_one' := one_pow _
  map_zero' := zero_pow (by decide)
  map_mul' := fun _ _ ↦ mul_pow _ _ _
  map_add' := fun x y ↦ by rw [add_sq, h2, zero_mul, zero_mul, add_zero]

theorem square_det (h2 : (2 : K) = 0) (X : Mat K) : (quad X id id).det = X.det ^ 2 := by
  have he : quad X id id = (square h2).mapMatrix X := by
    ext i j
    exact (pow_two (X i j)).symm
  rw [he, ← RingHom.map_det]
  rfl


def quadratic (X B : Mat K) (p : Word) (a : Atom) :=
  (quad X a.1 p).det * B a.2.1 a.2.2

lemma weightedSum (h2 : (2 : K) = 0) (X B : Mat K) (p : Word) (a : Atom) :
    (∑ s : Perm, value X B s a * test X p s) = quadratic X B p a := by
  rw [quadratic,← det_transpose, det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [transpose_apply,quad,Matrix.of_apply,prod_mul_distrib,value,test,unit_one h2,one_mul]
  ring

lemma quadratic_zero (h2 : (2 : K) = 0) {X B : Mat K} (p : Word) (l : List Atom)
    (h : ∀ s, sumL l (value X B s) = 0) : sumL l (quadratic X B p) = 0 := by
  have hh : (∑ s, sumL l (fun a => value X B s a * test X p s)) = 0 := by
    simp only [sumL_mul_right,h,zero_mul,sum_const_zero]
  rw [sumL_switch l (fun a s => value X B s a * test X p s)] at hh
  simp_rw [weightedSum h2] at hh
  exact hh

end Rota.Six
