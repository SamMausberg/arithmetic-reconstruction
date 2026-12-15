import Arithmetic.Bases.FinalRow.RotaFieldRatio

/-!
# A common slope constraint

The rectangle relations put the five pairs of ratio and mixed row sum on
a line. The slope is independent of the column in the opposite frame.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def Cross (z r : Vec K) (s : K) : Prop :=
  ∀ i j, z i * (z i * r i + r j + s) = z j * (z j * r j + r i + s)

theorem collinear (h2 : (2 : K) = 0) {z r : Vec K} {s : K} (hc : Cross z r s)
    (hz : ¬Uniform z) (hr : total r = 0) :
    ∃ m : K, ∀ i, r i = m * (z i + total z) := by
  unfold Uniform at hz
  push Not at hz
  obtain ⟨i, j, hij⟩ := hz
  let m := (r i - r j) / (z i - z j)
  let d := r j - m * z j
  have he (k : Idx) : r k = m * z k + d := by
    unfold d m
    have hn := sub_ne_zero.mpr hij
    field_simp
    linear_combination -(hc i j) - hc j k - hc k i
  have hd : d = m * total z := by
    simp_rw [total, he, sum_add_distrib, ← mul_sum, five_sum h2] at hr
    exact ((add_zero_iff h2 _ _).mp hr).symm
  exact ⟨m, fun k ↦ by rw [he, hd, mul_add]⟩

def Law (X Y : Frame K) (a : Idx) (m : K) : Prop :=
  ∀ b i, rho X Y a b i = m * (ratio X Y a b i + total (ratio X Y a b))

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem slope : ∃ m : K, m ≠ 0 ∧ Law X Y a m := by
  have h (b : Idx) : ∃ m : K, ∀ i,
      rho X Y a b i = m * (ratio X Y a b i + total (ratio X Y a b)) := by
    obtain ⟨s, hs⟩ := ratio_cross h2 ht ha b
    exact collinear h2 (s := s) hs (ratio_not_uniform h2 ht ha b) (rho_sum h2 ht a b)
  choose m hm using h
  have hpair (b d : Idx) (hbd : b ≠ d) :
      m b * (ratio X Y a b ⬝ᵥ ratio X Y a d +
        total (ratio X Y a b) * total (ratio X Y a d)) = 1 := by
    have he := rho_dot h2 ht ha hbd
    simp_rw [dotProduct, hm b, mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ← mul_sum] at he
    exact he
  have heq (b d : Idx) : m b = m d := by
    by_cases hbd : b = d
    · rw [hbd]
    have hb := hpair b d hbd
    have hd := hpair d b (Ne.symm hbd)
    rw [dotProduct_comm, mul_comm (total _)] at hd
    exact mul_right_cancel₀ (right_ne_zero_of_mul (hb.trans_ne one_ne_zero)) (hb.trans hd.symm)
  have hn := hpair 0 1 (by decide)
  exact ⟨m 0, left_ne_zero_of_mul (hn.trans_ne one_ne_zero), fun b i ↦ by
    rw [hm b i, heq b 0]⟩

omit ht ha in
theorem weight_law {m : K} (hl : Law X Y a m) (b i : Idx) :
    weight X Y a b i = X.profile a i + m * (ratio X Y a b i + total (ratio X Y a b)) := by
  have he := hl b i
  unfold rho at he
  linear_combination he - X.profile a i * h2

end Rota.Field5.Two
