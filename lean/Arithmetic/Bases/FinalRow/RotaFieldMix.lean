import Arithmetic.Bases.FinalRow.RotaFieldRectangle
import Mathlib.Tactic.FieldSimp

/-!
# Mixed projector entries in characteristic two

The rectangle identities force every overlap of the two frames to be
nonzero, with reciprocal overlap of the opposite dual and primal vector.
They also force each column to be supported on one or five coordinates.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

def mix (A B : Mat K) : Mat K :=
  Matrix.of fun i j ↦ A i i * B j j + A i j * B j i

def Twisted (X Y : Frame K) : Prop := ∀ a b, Rectangle (mix (X.proj a) (Y.proj b))

def overlap (X Y : Frame K) (a b : Idx) := X.u a ⬝ᵥ Y.x b

variable {X Y : Frame K}

theorem mix_swap (A B : Mat K) (i j : Idx) : mix B A j i = mix A B i j := by
  simp only [mix, of_apply]
  ring

theorem Twisted.swap (ht : Twisted X Y) : Twisted Y X := by
  intro b a i k j l hij hil hkj hkl
  simp_rw [mix_swap (X.proj a)]
  rw [add_comm (mix _ _ l i)]
  exact ht a b j l i k hij.symm hkj.symm hil.symm hkl.symm

theorem mix_row (a b i : Idx) :
    rowSum (mix (X.proj a) (Y.proj b)) i =
      X.x a i * (X.u a i + overlap X Y a b * Y.u b i) := by
  have he (j : Idx) :
      mix (X.proj a) (Y.proj b) i j =
      X.x a i * (X.u a i * Y.profile b j + (X.u a j * Y.x b j) * Y.u b i) := by
    simp only [mix, Frame.proj, Frame.profile, of_apply]
    ring
  simp_rw [rowSum, he, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, Y.trace, mul_one]
  rfl

theorem mix_col (a b i : Idx) :
    colSum (mix (X.proj a) (Y.proj b)) i =
      Y.x b i * (Y.u b i + overlap Y X b a * X.u a i) := by
  simp_rw [colSum, mix_swap (Y.proj b)]
  exact mix_row b a i

theorem mix_total (a b : Idx) :
    (∑ i, rowSum (mix (X.proj a) (Y.proj b)) i) =
      1 + overlap X Y a b * overlap Y X b a := by
  have he (i : Idx) :
      rowSum (mix (X.proj a) (Y.proj b)) i =
      X.profile a i + overlap X Y a b * (Y.u b i * X.x a i) := by
    rw [mix_row, Frame.profile]
    ring
  simp_rw [he, sum_add_distrib, ← mul_sum, X.trace]
  rfl

namespace Two

variable (h2 : (2 : K) = 0) (ht : Twisted X Y)
include h2 ht

theorem mix_data (a b : Idx) :
    overlap X Y a b * overlap Y X b a = 1 ∧
    ∃ s : K, ∀ i j, i ≠ j →
      mix (X.proj a) (Y.proj b) i j =
      colSum (mix (X.proj a) (Y.proj b)) i + rowSum (mix (X.proj a) (Y.proj b)) j + s := by
  have hd (i : Idx) : mix (X.proj a) (Y.proj b) i i = 0 := twice h2 _
  obtain ⟨he, hs⟩ := rect_sums h2 hd (ht a b)
  rw [mix_total, add_zero_iff h2] at he
  exact ⟨he.symm, hs⟩

theorem reciprocal (a b : Idx) : overlap X Y a b * overlap Y X b a = 1 :=
  (mix_data h2 ht a b).1

theorem nonzero (a b : Idx) : overlap X Y a b ≠ 0 :=
  left_ne_zero_of_mul ((reciprocal h2 ht a b).trans_ne one_ne_zero)

theorem disjoint_axes {a b i : Idx} (ha : Axis (X.x a) i) (hb : Axis (Y.x b) i) :
    False := by
  obtain ⟨c, hc⟩ := exists_ne a
  have hn := nonzero h2 ht c b
  simp [overlap, hb.dot, X.axis_zero ha hc] at hn

theorem disjoint_lines {a b : Idx} {c : K} (h : ∀ i, Y.x b i = c * X.x a i) :
    False := by
  obtain ⟨d, hd⟩ := exists_ne a
  have hn := nonzero h2 ht d b
  have he : Y.x b = c • X.x a := funext h
  simp [overlap, he, dotProduct_smul, X.dot_other hd] at hn

theorem row_const {a i : Idx} (hi : X.x a i = 0) (b : Idx) :
    ∃ c : K, ∀ j, j ≠ i → X.x a j * (X.u a j + overlap X Y a b * Y.u b j) = c := by
  let C := mix (X.proj a) (Y.proj b)
  obtain ⟨s, hs⟩ := (mix_data h2 ht a b).2
  refine ⟨- colSum C i - s, ?_⟩
  intro j hj
  have hz : C i j = 0 := by simp [C, mix, Frame.proj, hi]
  change mix _ _ i j = 0 at hz
  rw [hs i j hj.symm, mix_row] at hz
  unfold C
  linear_combination hz

theorem column_type (a : Idx) : Solid (X.x a) ∨ ∃ i, Axis (X.x a) i := by
  by_cases h : Solid (X.x a)
  · exact Or.inl h
  right
  unfold Solid at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  let I := univ.erase i
  have hI : #I = 4 := by simp [I, card_erase_of_mem]
  have hother : ∃ j ∈ I, X.x a j = 0 := by
    by_contra! hn
    have hd : #I ≤ 2 := by
      apply Y.flip.dim_two I (X.u a) (fun j ↦ (X.x a j)⁻¹)
      intro b
      obtain ⟨c, hc⟩ := row_const h2 ht hi b
      refine ⟨-(overlap X Y a b)⁻¹, c / overlap X Y a b, ?_⟩
      intro j hj
      change Y.u b j = _
      rw [← hc j (mem_erase.mp hj).1]
      have hov := nonzero h2 ht a b
      have hx := hn j hj
      field_simp
      ring
    omega
  obtain ⟨k, hk, hk0⟩ := hother
  let J := univ.filter (fun j ↦ X.x a j ≠ 0)
  have hd : #J + #(univ : Finset Idx) ≤ 6 := by
    apply Y.flip.dim_one J univ (X.u a)
    intro b _
    obtain ⟨c, hc⟩ := row_const h2 ht hi b
    refine ⟨-(overlap X Y a b)⁻¹, ?_⟩
    intro j hj
    change Y.u b j = _
    have hx := (mem_filter.mp hj).2
    have hji : j ≠ i := by intro he; exact hx (he ▸ hi)
    have hz := hc k (mem_erase.mp hk).1
    rw [hk0, zero_mul] at hz
    have hj' := hc j hji
    rw [← hz] at hj'
    have hh := (mul_eq_zero.mp hj').resolve_left hx
    have hov := nonzero h2 ht a b
    field_simp
    linear_combination hh
  rw [card_univ, Fintype.card_fin] at hd
  obtain ⟨j, hj⟩ := X.exists_ne_zero a
  refine ⟨j, hj, ?_⟩
  intro l hl
  by_contra hn
  have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ _, hj⟩
  have hlJ : l ∈ J := mem_filter.mpr ⟨mem_univ _, hn⟩
  exact hl (card_le_one.mp (by omega : #J ≤ 1) l hlJ j hjJ)

theorem dense_of_coordinate (hc : X.Coordinate) : Y.Dense := by
  obtain ⟨p, hp⟩ := hc
  intro b
  rcases column_type h2 ht.swap b with hs | ⟨i, hi⟩
  · exact hs
  obtain ⟨a, rfl⟩ := p.surjective i
  exact (disjoint_axes h2 ht (hp a) hi).elim

end Two
end Rota.Field5
