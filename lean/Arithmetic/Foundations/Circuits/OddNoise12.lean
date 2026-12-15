import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! The conditional second-moment estimate for a whole level of shortened terms.
The index i records the retained coordinates and their values. Given i the
two inputs have the same conditional law and are sampled independently. -/
namespace OddNoise
open Finset
variable {K I X : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Fintype X]

/-- Here w is the law of the shared data, u is the conditional law of the
first input restricted to the retained-witness event, and its sum over inputs is the
conditional probability of the second input retaining a witness too.
The upper estimate is for each fixed first input, after averaging over
the shared data. The estimate for the entire level loses no factor for
the number of different witnesses. -/
theorem level_error (w : I → K) (u : I → X → K) (b : X → K)
    (a ε : K) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ x, 0 ≤ b x)
    (mass : ∑ i, w i = 1)
    (retained : ∀ x, a * b x ≤ ∑ i, w i * u i x)
    (extension : ∀ x, ∑ i, w i * u i x * (∑ y, u i y) ≤ ε * b x) :
    (∑ x, b x) * a^2 ≤ ε := by
  let δ := ∑ x, b x
  let v := fun i => ∑ x, u i x
  have hd : 0 ≤ δ := sum_nonneg (fun x _ => hb x)
  obtain h | h := hd.eq_or_lt
  · change δ * a^2 ≤ ε
    rw [← h, zero_mul]
    exact he
  have low : a * δ ≤ ∑ i, w i * v i := by
    unfold δ v
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_le_sum (fun x _ => retained x)
  have high : ∑ i, w i * v i ^ 2 ≤ ε * δ := by
    calc
      _ = ∑ i, ∑ x, w i * u i x * (∑ y, u i y) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul, ← mul_sum, mul_assoc, ← sq]
      _ ≤ _ := by
        rw [sum_comm]
        unfold δ
        rw [mul_sum]
        exact sum_le_sum (fun x _ => extension x)
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (r := fun i => w i * v i) (f := w) (g := fun i => w i * v i ^ 2)
    univ (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (by
      intro i _
      ring)
  rw [mass, one_mul] at cs
  have z : (a * δ)^2 ≤ ε * δ := (pow_le_pow_left₀ (mul_nonneg ha hd) low 2).trans
    (cs.trans high)
  apply le_of_mul_le_mul_right _ h
  change δ * a^2 * δ ≤ ε * δ
  convert z using 1
  ring

end OddNoise
