import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two additions with the same product. We need only a right identity,
left cancellation, associativity and distributivity for the second addition.
The difference between the additions is measured in the original ring. -/

namespace Defect

variable {R : Type*} [CommRing R]

def gap (op : R → R → R) (x y : R) : R := op x y - (x + y)

structure Laws (op : R → R → R) : Prop where
  zero : ∀ x, op x 0 = x
  cancel : ∀ x y z, op x y = op x z → y = z
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  dist : ∀ a x y, op (a*x) (a*y) = a * op x y
  left : ∀ x y z, gap op (x+y) z = gap op x z + gap op y z
  right : ∀ x y z, gap op x (y+z) = gap op x y + gap op x z

variable {op : R → R → R}

theorem law_formula (op : R → R → R) (x y : R) :
    op x y = x + y + gap op x y := by unfold gap; ring

namespace Laws

variable (h : Laws op)
include h

theorem scale (a x y : R) : gap op (a*x) (a*y) = a * gap op x y := by
  unfold gap
  rw [h.dist]
  ring

theorem gap_assoc (x y z : R) :
    gap op (gap op x y) z = gap op x (gap op y z) := by
  have ha := h.assoc x y z
  rw [law_formula op (op x y) z, law_formula op x (op y z),
      law_formula op x y, law_formula op y z,
      h.left, h.left, h.right, h.right] at ha
  linear_combination ha

theorem polarized (a x y : R) : gap op (a*x) y + gap op x (a*y) = 0 := by
  have hs := h.scale (a + 1) x y
  rw [add_mul, one_mul, add_mul, one_mul, h.left, h.right, h.right, h.scale] at hs
  linear_combination hs

theorem twice (x y : R) : gap op x y + gap op x y = 0 := by
  simpa only [one_mul] using h.polarized 1 x y

theorem balanced (a x y : R) : gap op (a*x) y = gap op x (a*y) := by
  exact add_right_cancel ((h.polarized a x y).trans (h.twice x (a*y)).symm)

theorem zero_right (x : R) : gap op x 0 = 0 := by
  simp [gap, h.zero]

theorem zero_left (x : R) : gap op 0 x = 0 := by
  have he := h.left 0 0 x
  rw [zero_add] at he
  linear_combination -he

theorem diagonal (x : R) : gap op x x = x * gap op 1 1 := by
  simpa only [mul_one] using h.scale x 1 1

theorem from_product (x y : R) : gap op x y = gap op 1 (x*y) := by
  simpa only [mul_one] using h.balanced x 1 y

/-- Moving a scalar across a gap becomes legal after multiplication
by an arbitrary gap. -/
theorem move (u v a y z : R) :
    (a * gap op y z) * gap op u v = gap op (a*y) z * gap op u v := by
  let w := a * gap op y z - gap op (a*y) z
  have ann (x : R) : gap op x w = 0 := by
    have eq : gap op x (a * gap op y z) = gap op x (gap op (a*y) z) := by
      rw [← h.balanced, ← h.gap_assoc, h.balanced a x y, h.gap_assoc]
    have cut : w + gap op (a*y) z = a * gap op y z := sub_add_cancel _ _
    apply add_right_cancel (b := gap op x (gap op (a*y) z))
    rw [← h.right, cut, eq, zero_add]
  have ha : w * gap op u v = 0 := by
    rw [← h.scale, mul_comm w u, h.balanced, h.from_product w (u * (w*v)),
        mul_comm w, ← h.from_product, ann]
  exact sub_eq_zero.mp (by rw [← sub_mul]; exact ha)

theorem relation (u v a z : R) :
    gap op u v * gap op a z = gap op u v * (a*z) * gap op 1 1 := by
  have hz := h.move u v (a*z) 1 1
  rw [mul_one, h.from_product (a*z) 1, mul_one, ← h.from_product] at hz
  rw [mul_comm (gap op u v) (gap op a z), ← hz]
  ring

theorem twice_one (x : R) :
    gap op 1 (gap op 1 x) = gap op 1 (gap op 1 1 * x) := by
  rw [← h.gap_assoc, h.from_product]

theorem scaled_one (a t : R) :
    gap op 1 (a^2 * t) = a * gap op 1 t := by
  rw [← h.scale, mul_one, h.from_product a, pow_two, mul_assoc]

/-- The square of the gap at one is itself a gap-idempotent.
Left cancellation for the second addition then forces it to vanish. -/
theorem base_square : gap op 1 1 ^ 2 = 0 := by
  let c := gap op 1 1
  have fixed : gap op 1 (c^2) = c^2 := by
    rw [pow_two, ← h.from_product, h.diagonal]
  have hc : c^2 = c^2 * c := by
    calc
      c^2 = gap op 1 (gap op 1 (c^2)) := by rw [fixed, fixed]
      _ = gap op 1 (c*c^2) := h.twice_one _
      _ = c * gap op 1 c := by rw [mul_comm c, h.scaled_one]
      _ = c * (1*c) * c := h.relation 1 1 1 c
      _ = c^2 * c := by ring
  have e : gap op (c^2) (c^2) = c^2 := (h.diagonal _).trans hc.symm
  have e2 := h.twice (c^2) (c^2)
  rw [e] at e2
  apply h.cancel (c^2)
  change op (c^2) (c^2) = op (c^2) 0
  rw [h.zero, law_formula op, e, e2, zero_add]

theorem kills_base (x y : R) : gap op 1 1 * gap op x y = 0 := by
  rw [h.relation, mul_comm (gap op 1 1) (x*y), mul_assoc, ← pow_two, h.base_square, mul_zero]

theorem square_zero (u v x y : R) : gap op u v * gap op x y = 0 := by
  rw [h.relation, mul_comm (gap op u v) (x*y), mul_assoc, mul_comm (gap op u v),
      h.kills_base, mul_zero]

theorem four_inputs (u v x y : R) : gap op (gap op u v) (gap op x y) = 0 := by
  rw [h.from_product, h.square_zero, h.zero_right]

theorem reduced (hnil : ∀ x : R, x^2 = 0 → x = 0) (x y : R) : op x y = x + y := by
  apply sub_eq_zero.mp
  apply hnil
  rw [pow_two]
  exact h.square_zero x y x y

theorem doubling_injective (hn : Function.Injective (fun x : R => x+x)) (x y : R) :
    op x y = x + y := by
  apply sub_eq_zero.mp
  apply hn
  change gap op x y + gap op x y = 0 + 0
  rw [h.twice, zero_add]

omit h in
def differences (op : R → R → R) : Ideal R :=
  Ideal.span {t | ∃ x y, gap op x y = t}

theorem ideal_square_zero : (differences op) ^ 2 = ⊥ := by
  rw [pow_two, differences, Ideal.span_mul_span]
  apply le_bot_iff.mp
  rw [Ideal.span_le]
  simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, Set.mem_setOf_eq]
  rintro _ ⟨u, v, rfl⟩ _ ⟨x, y, rfl⟩
  exact h.square_zero u v x y

theorem ideal_twice : Ideal.span ({2} : Set R) * differences op = ⊥ := by
  rw [differences, Ideal.span_mul_span]
  apply le_bot_iff.mp
  rw [Ideal.span_le]
  simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, Set.mem_setOf_eq,
             Set.mem_singleton_iff]
  rintro _ rfl _ ⟨x, y, rfl⟩
  rw [two_mul, h.twice]
  exact (⊥ : Ideal R).zero_mem

end Laws
end Defect
