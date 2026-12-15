import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Two quartets of planes in order ten

We start after compactness and extraction of a nonzero relation for
each quartet. The two real systems from the limit are incompatible
when the second correction uses δ = 1/16. No genericity assumption or
choice of a finite slope is made.
-/

namespace Quartets21
structure Side where
  s : ℝ
  t : ℝ
  v : ℝ
  q : ℝ
  r : ℝ
  z : ℝ
  x : 0 < s^2 + t^2 + v^2
  w : 0 < q^2 + r^2 + z^2
  e₁ : 2*s*(2*q+r+z) + (t+v)*q = 0
  e₂ : (s+v)*r + (t-s)*z = 0
  e₃ : s*(2*q+r+z+r) + t*(q+z) = 0

noncomputable section
namespace Side
def L (a : Side) := 5*a.q + 3*a.r
def W (a : Side) := 4*(a.L+a.z)
def U (a : Side) := a.v-a.t
def P (a : Side) := 16*a.s^2+2*a.s*a.v+a.v^2+15*a.t^2-2*a.s*a.t
def Q (a : Side) := 8*a.s^2+6*a.s*a.v+2*a.v^2+3*a.t^2+a.t*a.v
def gain (a : Side) := a.P / a.Q
def b (a : Side) := a.U / a.t
def slope (a : Side) := a.W / a.L

theorem positive (a : Side) : 0 < a.P ∧ 0 < a.Q ∧ a.P < 16*a.Q := by
  unfold P Q
  refine ⟨?_, ?_, ?_⟩
  · linarith only [a.x, sq_nonneg (2*a.s+a.v), sq_nonneg (a.t-a.s),
      sq_nonneg a.t, sq_nonneg a.s]
  · linarith only [a.x, sq_nonneg (7*a.s+3*a.v), sq_nonneg (2*a.t+a.v),
      sq_nonneg a.s, sq_nonneg a.t, sq_nonneg a.v]
  · linarith only [a.x, sq_nonneg (100*a.s+47*a.v), sq_nonneg (a.s+a.t),
      sq_nonneg (4*a.t+2*a.v), sq_nonneg a.t, sq_nonneg a.v, sq_nonneg a.s]

theorem bounds (a : Side) : 0 < a.gain ∧ a.gain < 16 :=
  ⟨div_pos a.positive.1 a.positive.2.1, (div_lt_iff₀ a.positive.2.1).2 a.positive.2.2⟩

theorem identity (a : Side) : a.t*a.W = (a.U+a.gain*a.t)*a.L := by
  have hq := a.positive.2.1.ne'
  unfold gain
  field_simp
  unfold U W L P Q
  linear_combination
    -2*(9*a.s*a.v-19*a.s*a.t+3*a.t^2-18*a.t*a.v+5*a.v^2)*a.e₁ +
    -2*(10*a.s*a.v-14*a.s*a.t-3*a.t^2-12*a.t*a.v+3*a.v^2)*a.e₂ +
    -2*(a.t-a.v)*(8*a.s-3*a.t+7*a.v)*a.e₃

theorem left (a : Side) (ht : a.t = 0) : a.U ≠ 0 := by
  intro h
  have hv : a.v = 0 := by simpa [U, ht] using h
  have hs : a.s ≠ 0 := by
    intro hh
    have hx := a.x
    simp [ht, hv, hh] at hx
  have h₁ : 2*a.q+a.r+a.z = 0 := by
    apply (mul_eq_zero.mp (show a.s * (2*a.q+a.r+a.z) = 0 by
      linear_combination a.e₁ / 2 - a.q / 2 * ht - a.q / 2 * hv)).resolve_left hs
  have h₂ : a.r-a.z = 0 := by
    apply (mul_eq_zero.mp (show a.s * (a.r-a.z) = 0 by
      linear_combination a.e₂ - a.r * hv - a.z * ht)).resolve_left hs
  have h₃ : 2*a.q+a.r+a.z+a.r = 0 := by
    apply (mul_eq_zero.mp (show a.s * (2*a.q+a.r+a.z+a.r) = 0 by
      linear_combination a.e₃ - (a.q+a.z)*ht)).resolve_left hs
  have hr : a.r = 0 := by linarith only [h₁,h₃]
  have hz : a.z = 0 := by linarith only [hr,h₂]
  have hq : a.q = 0 := by linarith only [hr,hz,h₁]
  have hw := a.w
  simp [hr,hz,hq] at hw

theorem right (a : Side) (hl : a.L = 0) : a.W ≠ 0 := by
  intro h
  have hz : a.z = 0 := by unfold W at h; linarith only [hl,h]
  unfold L at hl
  have hq : a.q ≠ 0 := by
    intro hh
    have hr : a.r = 0 := by linarith only [hl,hh]
    have hw := a.w
    simp [hr,hz,hh] at hw
  have h₁ : 2*a.s+3*a.t+3*a.v = 0 := by
    apply (mul_eq_zero.mp (show a.q * (2*a.s+3*a.t+3*a.v) = 0 by
      linear_combination 3*a.e₁ - 2*a.s*hl - 6*a.s*hz)).resolve_left hq
  have h₂ : a.s+a.v = 0 := by
    apply (mul_eq_zero.mp (show a.q * (a.s+a.v) = 0 by
      linear_combination ((a.s+a.v)*hl - 3*a.e₂ + 3*(a.t-a.s)*hz)/5)).resolve_left hq
  have h₃ : -4*a.s+3*a.t = 0 := by
    apply (mul_eq_zero.mp (show a.q * (-4*a.s+3*a.t) = 0 by
      linear_combination 3*a.e₃ - 2*a.s*hl - 3*(a.s+a.t)*hz)).resolve_left hq
  have hs : a.s = 0 := by linarith only [h₁,h₂,h₃]
  have ht : a.t = 0 := by linarith only [hs,h₃]
  have hv : a.v = 0 := by linarith only [hs,h₂]
  have hx := a.x
  simp [hs,ht,hv] at hx

theorem infinity (a : Side) : a.t = 0 ↔ a.L = 0 := by
  have h := a.identity
  constructor
  · intro ht
    rw [ht, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (a.left ht)
  · intro hl
    rw [hl, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (a.right hl)

theorem step (a : Side) (ht : a.t ≠ 0) : a.slope = a.b+a.gain := by
  have hl := mt a.infinity.mpr ht
  unfold slope b
  field_simp
  linear_combination a.identity
end Side

/-- Cross conditions after clearing denominators, including vertical lines.
The second is the transverse condition with δ = 1/16. -/
theorem incompatible (a b : Side)
    (h₁ : b.U * a.L = b.t * a.W)
    (h₂ : a.U * (16*b.L-b.W) = 16*a.t * b.W) : False := by
  have ht : a.t ≠ 0 := by
    intro ha
    have hl := a.infinity.mp ha
    rw [hl,mul_zero] at h₁
    have hb := (mul_eq_zero.mp h₁.symm).resolve_right (a.right hl)
    have hk := b.infinity.mp hb
    rw [hk,ha,mul_zero,zero_sub,zero_mul] at h₂
    exact (mul_ne_zero (a.left ha) (neg_ne_zero.mpr (b.right hk))) h₂
  have hl : a.L ≠ 0 := mt a.infinity.mpr ht
  have hu : b.t ≠ 0 := by
    intro hb
    rw [hb,zero_mul] at h₁
    exact (mul_ne_zero (b.left hb) hl) h₁
  have hk : b.L ≠ 0 := mt b.infinity.mpr hu
  have eq₁ : b.b = a.slope := (div_eq_div_iff hu hl).mpr (by
    rw [h₁, mul_comm])
  have eq₂ : a.b * (16-b.slope) = 16*b.slope := by
    unfold Side.b Side.slope
    field_simp
    linear_combination h₂
  let g := a.gain + b.gain
  have ga := a.bounds
  have gb := b.bounds
  have hpos : 0 < g := add_pos ga.1 gb.1
  have hlt : g < 32 := by unfold g; linarith only [ga.2,gb.2]
  have e : b.slope = a.b + g := by
    rw [b.step hu, eq₁, a.step ht, add_assoc]
  rw [e] at eq₂
  nlinarith only [eq₂, sq_nonneg (2*a.b+g), mul_pos hpos (sub_pos.mpr hlt), hpos]

end
end Quartets21
