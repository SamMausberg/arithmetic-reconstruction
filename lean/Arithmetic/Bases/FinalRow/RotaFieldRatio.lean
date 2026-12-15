import Arithmetic.Bases.FinalRow.RotaFieldMix

/-!
# Normalized coordinate ratios

Fix a full column x. Dividing the coordinates by x makes that column
all ones. The scalar for each opposite column y is chosen so that the
dual of x takes value one on y. The reciprocal scalar is used for the
dual of y.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def ratio (X Y : Frame K) (a b : Idx) : Vec K :=
  fun i ↦ Y.x b i / (X.x a i * overlap X Y a b)

def weight (X Y : Frame K) (a b : Idx) : Vec K :=
  fun i ↦ X.x a i * overlap X Y a b * Y.u b i

def rho (X Y : Frame K) (a b : Idx) : Vec K :=
  fun i ↦ X.profile a i + weight X Y a b i

def total (z : Vec K) := ∑ i, z i

theorem mix_row_rho (a b i : Idx) :
    rowSum (mix (X.proj a) (Y.proj b)) i = rho X Y a b i := by
  rw [mix_row]
  unfold rho weight Frame.profile
  ring

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))

include h2 ht in
theorem rho_sum (a b : Idx) : total (rho X Y a b) = 0 := by
  simp_rw [total, ← mix_row_rho, mix_total, reciprocal h2 ht, twice h2]

include h2 ht ha

theorem ratio_val (b i : Idx) :
    Y.x b i = ratio X Y a b i * (X.x a i * overlap X Y a b) := by
  rw [ratio, div_mul_cancel₀ _ (mul_ne_zero (ha i) (nonzero h2 ht a b))]

theorem ratio_ne {b : Idx} (hb : Solid (Y.x b)) (i : Idx) : ratio X Y a b i ≠ 0 :=
  div_ne_zero (hb i) (mul_ne_zero (ha i) (nonzero h2 ht a b))

theorem ratio_profile (b i : Idx) :
    Y.profile b i = ratio X Y a b i * weight X Y a b i := by
  rw [Frame.profile, ratio_val h2 ht ha b i]
  unfold weight
  ring

theorem ratio_dot (b : Idx) : X.profile a ⬝ᵥ ratio X Y a b = 1 := by
  have he (i : Idx) : X.profile a i * ratio X Y a b i =
      X.u a i * Y.x b i / overlap X Y a b := by
    have hx := ha i
    have hn := nonzero h2 ht a b
    rw [Frame.profile, ratio]
    field_simp
  simp_rw [dotProduct, he, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (nonzero h2 ht a b)

theorem weight_dot {b d : Idx} (hbd : b ≠ d) :
    weight X Y a b ⬝ᵥ ratio X Y a d = 0 := by
  have he (i : Idx) : weight X Y a b i * ratio X Y a d i =
      overlap X Y a b / overlap X Y a d * (Y.u b i * Y.x d i) := by
    have hx := ha i
    have hn := nonzero h2 ht a d
    rw [weight, ratio]
    field_simp
  simp_rw [dotProduct, he, ← mul_sum]
  rw [show (∑ i, Y.u b i * Y.x d i) = 0 from Y.dot_other hbd, mul_zero]

theorem rho_dot {b d : Idx} (hbd : b ≠ d) : rho X Y a b ⬝ᵥ ratio X Y a d = 1 := by
  change (X.profile a + weight X Y a b) ⬝ᵥ ratio X Y a d = 1
  rw [add_dotProduct, ratio_dot h2 ht ha, weight_dot h2 ht ha hbd, add_zero]

theorem rho_nonzero (b : Idx) : ∃ i, rho X Y a b i ≠ 0 := by
  by_contra! he
  obtain ⟨d, hd⟩ := exists_ne b
  have hh := rho_dot h2 ht ha hd.symm
  simp [dotProduct, he] at hh

theorem ratio_not_uniform (b : Idx) : ¬ Uniform (ratio X Y a b) := by
  intro hu
  apply disjoint_lines h2 ht (a := a) (b := b) (c := ratio X Y a b 0 * overlap X Y a b)
  intro i
  rw [ratio_val h2 ht ha b i, hu i 0]
  ring

theorem mix_col_rho (b i : Idx) :
    colSum (mix (X.proj a) (Y.proj b)) i = ratio X Y a b i * rho X Y a b i := by
  rw [mix_col, ratio_val h2 ht ha b i, rho, Frame.profile, weight]
  linear_combination ratio X Y a b i * X.x a i * X.u a i * reciprocal h2 ht a b

theorem mix_rat (b i j : Idx) :
    mix (X.proj a) (Y.proj b) i j =
    ratio X Y a b j * (X.profile a i * weight X Y a b j + X.profile a j * weight X Y a b i) := by
  simp only [mix, Frame.proj, of_apply, Frame.profile, weight]
  rw [ratio_val h2 ht ha b j]
  ring

theorem mix_add (b : Idx) :
    ∃ s : K, ∀ i j, i ≠ j →
      mix (X.proj a) (Y.proj b) i j =
      ratio X Y a b i * rho X Y a b i + rho X Y a b j + s := by
  obtain ⟨s, hs⟩ := (mix_data h2 ht a b).2
  exact ⟨s, fun i j hij ↦ by rw [hs i j hij, mix_col_rho h2 ht ha, mix_row_rho]⟩

theorem ratio_cross (b : Idx) :
    ∃ s : K, ∀ i j,
      ratio X Y a b i * (ratio X Y a b i * rho X Y a b i + rho X Y a b j + s) =
      ratio X Y a b j * (ratio X Y a b j * rho X Y a b j + rho X Y a b i + s) := by
  obtain ⟨s, hs⟩ := mix_add h2 ht ha b
  refine ⟨s, ?_⟩
  intro i j
  by_cases hij : i = j
  · rw [hij]
  rw [← hs i j hij, ← hs j i (Ne.symm hij), mix_rat h2 ht ha, mix_rat h2 ht ha]
  ring

theorem ratio_scale {b : Idx} {I : Finset Idx} {p : K}
    (hp : ∀ i ∈ I, ratio X Y a b i = p) :
    ∃ c : K, ∀ i ∈ I, Y.x b i = c * X.x a i := by
  refine ⟨p * overlap X Y a b, ?_⟩
  intro i hi
  rw [ratio_val h2 ht ha b i, hp i hi]
  ring

end Rota.Field5.Two
