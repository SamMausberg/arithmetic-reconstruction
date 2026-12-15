import Arithmetic.Foundations.Completion.CirculantData21
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# A strict lower bound for the 120 by 120 integer Gram matrix in Paper NM

The rows are indexed by an orbit of triples and a shift modulo ten.
The numerical certificate in CirculantData21 is checked by the kernel.
A separate integer calculation identifies this matrix with the quadratic
form in the paper. The Plücker identities and the geometry are not assumed
to be formally verified.
-/
namespace Circulant21
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Ix := Fin 12 × Fin 10

def G (i j : Ix) : ℤ := M i.1.val j.1.val (j.2 - i.2).val

def U (i j : Ix) : ℤ := R i.1.val j.1.val (j.2 - i.2).val

def error (i j : Ix) : ℤ := diff i.1.val j.1.val (j.2 - i.2).val

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

lemma dot_eq (i j : Ix) :
    dot i.1.val j.1.val (j.2 - i.2).val = ∑ k : Ix, U k i * U k j := by
  rw [Fintype.sum_prod_type, dot, sumTo_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [sumTo_eq]
  apply Fintype.sum_equiv (Equiv.subLeft i.2)
  intro r
  change R k.val i.1.val r.val * R k.val j.1.val ((r.val + (j.2 - i.2).val) % 10) =
    R k.val i.1.val (i.2 - (i.2 - r)).val * R k.val j.1.val (j.2 - (i.2 - r)).val
  rw [sub_sub_cancel, ← Fin.val_add, show r + (j.2 - i.2) = j.2 - (i.2 - r) by abel]

lemma pointwise (i j : Ix) :
    1152921504606846976 * (G i j : ℝ) =
    (if i = j then 144115188075855872 else 0) +
      (∑ k : Ix, (U k i : ℝ) * U k j) + (error i j : ℝ) := by
  have d : diag i.1.val j.1.val (j.2 - i.2).val =
      (if i = j then 144115188075855872 else 0) := by
    unfold diag
    have e : ((i.1.val = j.1.val) ∧ (j.2 - i.2).val = 0) ↔ i = j := by
      constructor
      · rintro ⟨h, h'⟩
        exact Prod.ext (Fin.ext h) (sub_eq_zero.mp (Fin.ext h')).symm
      · rintro rfl
        simp
    simp only [e]
  unfold error diff G
  rw [dot_eq, d]
  push_cast
  ring

lemma double (x : Ix → ℝ) :
    ∑ i, ∑ j, (∑ k, (U k i : ℝ) * U k j) * x i * x j =
    ∑ k, (∑ i, (U k i : ℝ) * x i)^2 := by
  simp only [sum_mul, sq, mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_lower (x : Ix → ℝ) :
    (1 / 9 : ℝ) * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, (G i j : ℝ) * x i * x j := by
  have bound (i j : Ix) : |(error i j : ℝ)| ≤ 2000000000000 := by
    have h := estimate i.1 j.1 (j.2 - i.2)
    change (error i j).natAbs ≤ 2000000000000 at h
    have t := (show ((error i j).natAbs : ℝ) ≤ 2000000000000 by exact_mod_cast h)
    simpa using t
  have small (i j : Ix) :
      -1000000000000 * ((x i)^2 + (x j)^2) ≤ (error i j : ℝ) * x i * x j := by
    have h := mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg (x i * x j))
    rw [← abs_mul, ← mul_assoc] at h
    have y : |x i * x j| ≤ ((x i)^2 + (x j)^2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
    linarith [(abs_le.mp h).1]
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => small i j))
  have lower : (∑ i, ∑ j, -1000000000000 * ((x i)^2 + (x j)^2)) =
      -240000000000000 * ∑ i, x i ^ 2 := by
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [lower] at total
  have ex : 1152921504606846976 * (∑ i, ∑ j, (G i j : ℝ) * x i * x j) =
      144115188075855872 * (∑ i, x i ^ 2) + (∑ k, (∑ i, (U k i : ℝ) * x i)^2) +
        (∑ i, ∑ j, (error i j : ℝ) * x i * x j) := by
    rw [← double x]
    simp only [mul_sum, ← mul_assoc, pointwise, add_mul, sum_add_distrib, ite_mul, zero_mul]
    simp [sq, mul_assoc]
  have hu : 0 ≤ ∑ k, (∑ i, (U k i : ℝ) * x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [total, ex, hu, hx]

end Circulant21
