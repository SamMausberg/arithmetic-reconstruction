import Arithmetic.Bases.FinalRow.RotaFourCode

/-!
# Correctness of row codes in characteristic two

Rows of second-degree monomials are indexed by unordered pairs. A
nonzero minor has four distinct row indices, and its value in
characteristic two depends only on their unordered set.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4.Binary

theorem pair_small (i j : Idx) : pairIdx i j < 10 := by
  revert i j
  decide +kernel

theorem pair_same (i j k l : Idx) : pairIdx i j = pairIdx k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  revert i j k l
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem pack_data (a b c d : Fin 10) :
    let m := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)
    ((a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → pack m < 210) ∧
      (pack m < 210 → unpack (pack m) = m) := by
  revert a b c d
  decide +kernel

def pairWord (u x : Word) (i : Idx) : ℕ := pairIdx (u i) (x i)

theorem code_data (u x : Word) :
    (Function.Injective (pairWord u x) → code u x < 210) ∧
    (code u x < 210 → unpack (code u x) = mask (pairWord u x)) := by
  let f (i : Idx) : Fin 10 := ⟨pairWord u x i, pair_small _ _⟩
  obtain ⟨h₁, h₂⟩ := pack_data (f 0) (f 1) (f 2) (f 3)
  refine ⟨?_, h₂⟩
  intro hi
  have hj : Function.Injective f := fun i j he ↦ hi (congrArg Fin.val he)
  exact h₁ ⟨hj.ne (by decide), hj.ne (by decide), hj.ne (by decide), hj.ne (by decide),
    hj.ne (by decide), hj.ne (by decide)⟩

theorem mask_mem (f : Idx → ℕ) (k : ℕ) : (mask f).testBit k = true ↔ ∃ i, f i = k := by
  simp only [mask, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    exact ⟨3, h⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl (Or.inr hi))
  · exact Or.inl (Or.inr hi)
  exact Or.inr hi

variable {K : Type*} [Field K]

theorem unit_one (h2 : (2 : K) = 0) (u : ℤˣ) : ((u : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or u with h | h
  · simp [h]
  simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_eq_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h2; exact h2)

def quad (X : Mat K) (u x : Word) : Mat K := Matrix.of fun i j ↦ X (u i) j * X (x i) j

theorem quad_row (X : Mat K) {u x v y : Word} {i j : Idx}
    (he : pairWord u x i = pairWord v y j) : quad X u x i = quad X v y j := by
  funext k
  rcases pair_same _ _ _ _ he with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [quad, h, h']
  simp [quad, h, h', mul_comm]

theorem code_valid {X : Mat K} {u x : Word} (hn : (quad X u x).det ≠ 0) :
    code u x < 210 := by
  apply (code_data u x).1
  intro i j he
  by_contra h
  exact hn (Matrix.det_zero_of_row_eq h (quad_row X he))

theorem det_match (h2 : (2 : K) = 0) {X : Mat K} {u x v y : Word}
    (hn : (quad X u x).det ≠ 0) (he : code u x = code v y) :
    (quad X u x).det = (quad X v y).det := by
  have hc := code_valid hn
  have hm : mask (pairWord u x) = mask (pairWord v y) :=
    ((code_data u x).2 hc).symm.trans ((congrArg unpack he).trans
      ((code_data v y).2 (he ▸ hc)))
  have h (i : Idx) : ∃ j, pairWord v y j = pairWord u x i := by
    rw [← mask_mem, ← hm, mask_mem]
    exact ⟨i, rfl⟩
  choose p hp using h
  have hr (i : Idx) : quad X u x i = quad X v y (p i) := quad_row X (hp i).symm
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hne
    exact hn (Matrix.det_zero_of_row_eq hne (by rw [hr, hr, hij]))
  let r : Perm := Equiv.ofBijective p (hi.bijective_of_nat_card_le (le_refl _))
  have hq : quad X u x = (quad X v y).submatrix r id := by
    ext i j
    exact congrFun (hr i) j
  rw [hq, Matrix.det_permute, unit_one h2, one_mul]

theorem det_same (h2 : (2 : K) = 0) (X : Mat K) {u x v y : Word} (he : code u x = code v y) :
    (quad X u x).det = (quad X v y).det := by
  by_cases hn : (quad X u x).det = 0
  · by_cases hn' : (quad X v y).det = 0
    · exact hn.trans hn'.symm
    exact (det_match h2 hn' he.symm).symm
  exact det_match h2 hn he

def minor (X : Mat K) (c : ℕ) : K :=
  if h : ∃ b : Block, code b.1 b.2 = c then (quad X h.choose.1 h.choose.2).det else 0

theorem minor_code (h2 : (2 : K) = 0) (X : Mat K) (u x : Word) :
    minor X (code u x) = (quad X u x).det := by
  have h : ∃ b : Block, code b.1 b.2 = code u x := ⟨(u,x), rfl⟩
  rw [minor, dif_pos h]
  exact det_same h2 X h.choose_spec

end Rota.Field4.Binary
