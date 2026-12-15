import Arithmetic.Bases.LabelledGirth.RotaGirthParams
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Explicit estimates for the girth threshold
The continuous bound uses a single scale x = log n and y = exp (x/16).
No asymptotic statement from outside the library is assumed.
-/
noncomputable section
open Real
namespace Rota.Girth

structure Scale (n d a x y : ℝ) : Prop where
  ha : 1000 ≤ a
  hd : 1000 * a ≤ d
  hx : 1000000 * a ≤ x
  hy : y = exp (x / 16)
  hn : exp x = n
  cost : d ^ 2 ≤ n * x

namespace Scale

variable {n d a x y : ℝ} (w : Scale n d a x y)
include w

lemma n_pos : 0 < n := w.hn ▸ exp_pos _
lemma a_pos : 0 < a := by linarith [w.ha]
lemma d_pos : 0 < d := by linarith [w.hd,w.ha]
lemma x_big : 1000 ≤ x := by linarith [w.hx,w.ha]
lemma y_pos : 0 < y := w.hy.symm ▸ exp_pos _

lemma y_big : x ≤ y := by
  have h := pow_div_factorial_le_exp (x/16) (by linarith [w.x_big]) 2
  norm_num [Nat.factorial] at h
  rw [w.hy]
  nlinarith [w.x_big]

lemma y_large : 1000 * a ≤ y := by linarith [w.y_big, w.hx, w.ha]

lemma y_one : 1 ≤ y := by linarith [w.y_big,w.x_big]

lemma y_pow : y ^ 16 = n := by
  rw [w.hy, ← exp_nat_mul]
  convert w.hn using 2
  norm_num
  ring

lemma d_le : d ≤ y ^ 9 := by
  have hx : x ≤ y^2 := by nlinarith [w.y_big,w.y_one]
  have h : d^2 ≤ (y^9)^2 :=
    calc d^2 ≤ n*x := w.cost
         _ ≤ n*y^2 := mul_le_mul_of_nonneg_left hx w.n_pos.le
         _ = (y^9)^2 := by rw [← w.y_pow]; ring
  nlinarith [w.d_pos, pow_pos w.y_pos 9]

lemma spread : 1000 * a^2 * d ≤ n := by
  have ha := w.a_pos
  have hd := w.d_pos
  have hu := w.y_large
  have hs : 1000 * a ^ 2 ≤ y ^ 2 := by nlinarith
  calc 1000 * a^2 * d ≤ y^2 * y^9 := by gcongr; exact w.d_le
       _ = y^11 := by ring
       _ ≤ y^16 := pow_le_pow_right₀ w.y_one (by decide)
       _ = n := w.y_pow

lemma big : 100 * a * d ≤ n := by
  have ha := w.ha
  have hd := w.d_pos
  calc 100 * a * d ≤ 1000 * a ^ 2 * d := by gcongr <;> nlinarith
       _ ≤ n := w.spread

lemma n_big : 100 * a * x ≤ n := by
  have ha := w.a_pos
  have hx : 0 < x := by linarith [w.x_big]
  calc 100 * a * x ≤ y * y := by
        apply mul_le_mul _ w.y_big hx.le w.y_pos.le
        linarith [w.y_large]
       _ = y ^ 2 := by ring
       _ ≤ y ^ 16 := pow_le_pow_right₀ w.y_one (by decide)
       _ = n := w.y_pow

lemma ample : 5 ≤ n ∧ d+1 ≤ n := by
  have h : 1000 * d ≤ 100 * a * d := by
    apply mul_le_mul_of_nonneg_right _ w.d_pos.le
    linarith [w.ha]
  constructor <;> linarith [w.big,w.hd,w.ha]

end Scale
end Rota.Girth
