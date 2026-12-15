import Arithmetic.Bases.FinalRow.RotaFourMarkedForm
import Mathlib.Tactic.LinearCombination

/-!
# The rank-four prefix when two is nonzero

The marked alternations imply a mixed equation on each complementary
triple. Summation gives reciprocal overlaps and unit diagonal entries.
The original mixed equations then force any two opposite columns to be
proportional.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4.Odd

variable {K : Type*} [Field K]

theorem omit_comm (s : Idx) (f : Idx → Idx → K) :
    omitSlot s (fun i ↦ omitSlot s (f i)) =
      omitSlot s (fun j ↦ omitSlot s (fun i ↦ f i j)) := by
  simp only [omitSlot, sum_sub_distrib]
  rw [sum_comm]
  ring

theorem mixed_swap (A B : Mat K) (s : Idx) : mixed A B s = mixed B A s := by
  rw [mixed, omit_comm]
  simp only [mixed, mul_comm]

theorem sum_omit (s : Idx) (f : Idx → Idx → K) :
    ∑ b, omitSlot s (f b) = omitSlot s (fun i ↦ ∑ b, f b i) := by
  simp only [omitSlot, sum_sub_distrib]
  rw [sum_comm]

theorem sum_basis (A : Mat K) (Y : Frame K) (s : Idx) :
    ∑ b, mixed A (Y.proj b) s = mixed A 1 s := by
  unfold mixed
  rw [sum_omit]
  simp_rw [sum_omit, sum_sub_distrib, ← mul_sum, Frame.proj, Matrix.of_apply, Y.complete,
    Matrix.one_apply]

theorem mixed_unit (X : Frame K) (a s : Idx) :
    mixed (X.proj a) 1 s = 2 * (1 - X.profile a s) := by
  rw [← X.trace a]
  fin_cases s <;> simp +decide [mixed, omitSlot, Matrix.one_apply, Frame.proj, Frame.profile,
    Fin.sum_univ_four] <;> ring

theorem sum_mixed (A B : Mat K) :
    ∑ s, mixed A B s =
      2 * (∑ i, ∑ j, (A i i * B j j - A i j * B j i)) := by
  let f (i j : Idx) := A i i * B j j - A i j * B j i
  have he (s : Idx) : mixed A B s =
      (∑ i, ∑ j, f i j) - (∑ i, f i s) - (∑ j, f s j) := by
    have hz : f s s = 0 := sub_self _
    change omitSlot s (fun i ↦ omitSlot s (f i)) = _
    simp only [omitSlot, sum_sub_distrib, hz, sub_zero]
  simp_rw [he]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm (f := fun s i ↦ f i s)]
  change _ = 2 * (∑ i, ∑ j, f i j)
  push_cast
  ring

def cross (X Y : Frame K) (a b : Idx) := X.u a ⬝ᵥ Y.x b

theorem separated (X Y : Frame K) (a b i j : Idx) :
    X.proj a i i * Y.proj b j j - X.proj a i j * Y.proj b j i =
      X.profile a i * Y.profile b j - (Y.u b i * X.x a i) * (X.u a j * Y.x b j) := by
  simp only [Frame.proj, Frame.profile, Matrix.of_apply]
  ring

theorem sum_frame (X Y : Frame K) (a b : Idx) :
    ∑ s, mixed (X.proj a) (Y.proj b) s = 2 * (1 - cross Y X b a * cross X Y a b) := by
  rw [sum_mixed]
  simp only [separated, sum_sub_distrib, ← mul_sum, ← sum_mul, X.trace, Y.trace, one_mul]
  rfl

theorem omit_product (s : Idx) (f g : Idx → K) :
    omitSlot s (fun i ↦ omitSlot s (fun j ↦ f i * g j)) =
      omitSlot s f * omitSlot s g := by
  simp only [omitSlot, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

theorem omit_sub (s : Idx) (f g : Idx → K) :
    omitSlot s (fun i ↦ f i - g i) = omitSlot s f - omitSlot s g := by
  simp only [omitSlot, sum_sub_distrib]
  ring

theorem mixed_frame (X Y : Frame K) (a b s : Idx) :
    mixed (X.proj a) (Y.proj b) s = (1 - X.profile a s) * (1 - Y.profile b s) -
      (cross Y X b a - Y.u b s * X.x a s) * (cross X Y a b - X.u a s * Y.x b s) := by
  simp only [mixed, separated, omit_sub, omit_product]
  simp only [omitSlot, X.trace, Y.trace, cross, dotProduct]

def Vanish (X Y : Frame K) := ∀ a b s, mixed (X.proj a) (Y.proj b) s = 0

variable {X Y : Frame K} (h2 : (2 : K) ≠ 0) (h : Vanish X Y)
include h2 h

theorem diagonal (a i : Idx) : X.profile a i = 1 := by
  have he : (∑ b, mixed (X.proj a) (Y.proj b) i) = 0 := sum_eq_zero fun b _ ↦ h a b i
  rw [sum_basis, mixed_unit] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h2)).symm

theorem reciprocal (a b : Idx) : cross Y X b a * cross X Y a b = 1 := by
  have he : (∑ s, mixed (X.proj a) (Y.proj b) s) = 0 := sum_eq_zero fun s _ ↦ h a b s
  rw [sum_frame] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h2)).symm

theorem proportional (a b i : Idx) : Y.x b i = cross X Y a b * X.x a i := by
  have hs : Vanish Y X := fun b a s ↦ (mixed_swap _ _ _).trans (h a b s)
  have hx := diagonal h2 h a i
  have hy := diagonal h2 hs b i
  have he := h a b i
  rw [mixed_frame, hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at he
  unfold Frame.profile at hx hy
  rcases mul_eq_zero.mp he with h' | h'
  · have hp := reciprocal h2 h a b
    rw [sub_eq_zero.mp h'] at hp
    linear_combination X.x a i * cross X Y a b * hy - Y.x b i * hp
  rw [sub_eq_zero.mp h']
  linear_combination -Y.x b i * hx

theorem impossible : False := by
  have he : Y.x 0 = cross X Y 0 0 • X.x 0 := funext (proportional h2 h 0 0)
  have hp := reciprocal h2 h 1 0
  have hz : cross X Y 1 0 = 0 := by
    rw [cross, he, dotProduct_smul, X.dot_other (by decide : (1 : Idx) ≠ 0), smul_zero]
  rw [hz, mul_zero] at hp
  exact zero_ne_one hp

omit h in
theorem canonical {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix 1 X Y := by
  by_contra hn
  exact impossible h2 (X := Frame.ofMatrix X hx) (Y := Frame.ofMatrix Y hy) (mixed_zero hx hy hn h2)

end Rota.Field4.Odd
