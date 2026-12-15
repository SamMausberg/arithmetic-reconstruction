import Arithmetic.Readers.StorageLP

/-!
A direct dual certificate for the four-reader fixed-address program.
The order certificate charges each column to the first user. The
symmetric certificate splits its charge equally among all users.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

def coin (p : Prop) (w : ℝ) := if p then w else 0

def unitSplit (w : ℝ) (a b d e : Prop) :=
  coin (a) w + coin (a ∧ ¬(b ∧ (d ∨ e))) w +
    2 * coin (a ∧ ¬(b ∨ d ∨ e)) w

def rowSplit (w : ℝ) (a b d e : Prop) :=
  unitSplit w a b d e + unitSplit w a d b e + unitSplit w a e b d

set_option maxHeartbeats 600000 in
lemma split_total {w : ℝ} (hw : 0 ≤ w) (a b d e : Prop) :
    rowSplit w a b d e + rowSplit w b a d e +
      rowSplit w d a b e + rowSplit w e a b d ≤ 12*w := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> by_cases he : e <;>
    simp only [rowSplit,unitSplit,coin,ha,hb,hd,he,not_true_eq_false,not_false_eq_true,
      or_true,or_false,and_true,and_false,
      if_true,if_false] <;> linarith

lemma ordered_total {w : ℝ} (hw : 0 ≤ w) (a b d e : Prop) :
    coin (a) w + coin (b ∧ ¬a) w +
      coin (d ∧ ¬(a ∨ b)) w +
      coin (e ∧ ¬(a ∨ b ∨ d)) w ≤ w := by
  unfold coin
  by_cases ha : a
  · simp [ha]
  by_cases hb : b
  · simp [ha,hb]
  by_cases hd : d
  · simp [ha,hb,hd]
  by_cases he : e <;> simp [ha,hb,hd,he,hw]

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype C]
variable {A B D E : Submodule K V} {w : C → ℝ} {X : C → Submodule K V}
variable {a b d e : C → Prop}

namespace LPRow

lemma cross_quota (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    rd (cross A B D E) - rd A ≤ lpWeight w (fun c => a c ∧ ¬(b c ∧ (d c ∨ e c))) := by
  apply u.charge hw
  intro c ac ng
  refine ⟨ac,?_⟩
  rintro ⟨bc,dc|ec⟩
  · exact ng (inf_le_left.trans (sup_le (sup_le (u.included c ac) (v.included c bc))
      (s.included c dc)))
  · exact ng (inf_le_right.trans (sup_le (sup_le (u.included c ac) (v.included c bc))
      (t.included c ec)))

lemma pool_quota (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    rd (pool A B D E) - rd A ≤ lpWeight w (fun c => a c ∧ ¬(b c ∨ d c ∨ e c)) := by
  apply u.charge hw
  intro c ac ng
  refine ⟨ac,?_⟩
  rintro (bc|dc|ec)
  · exact ng ((pool_le_pair _ _ _ _).trans (sup_le (u.included c ac) (v.included c bc)))
  · exact ng (inf_le_left.trans (inf_le_right.trans (sup_le (u.included c ac) (s.included c dc))))
  · exact ng (inf_le_right.trans (sup_le (u.included c ac) (t.included c ec)))

lemma unit_split (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    unitPrice A B D E ≤ ∑ c, unitSplit (w c) (a c) (b c) (d c) (e c) := by
  unfold unitPrice unitSplit
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  exact add_le_add (add_le_add u.demand.ge (u.cross_quota v s t hw))
    (mul_le_mul_of_nonneg_left (u.pool_quota v s t hw) (by norm_num))

lemma row_split (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    rowPrice A B D E ≤ ∑ c, rowSplit (w c) (a c) (b c) (d c) (e c) := by
  unfold rowPrice rowSplit
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add (add_le_add (u.unit_split v s t hw) (u.unit_split s v t hw))
    (u.unit_split t v s hw)

lemma price_quota (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    price A B D E ≤ 12 * ∑ c, w c := by
  have p := add_le_add (add_le_add (add_le_add (u.row_split v s t hw) (v.row_split u s t hw))
    (s.row_split u v t hw)) (t.row_split u v s hw)
  apply p.trans
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => split_total (hw c) _ _ _ _)

lemma order_quota (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    orderPrice A B D E ≤ ∑ c, w c := by
  have j : rd (B ⊔ A) - rd B ≤ lpWeight w (fun c => b c ∧ ¬a c) :=
    v.charge hw (fun c bc ng => ⟨bc,fun ac => ng (sup_le (v.included c bc) (u.included c ac))⟩)
  have k : rd ((D ⊔ A) ⊓ (D ⊔ B)) - rd D ≤ lpWeight w (fun c => d c ∧ ¬(a c ∨ b c)) := by
    apply s.charge hw
    intro c dc ng
    refine ⟨dc,?_⟩
    rintro (ac|bc)
    · exact ng (inf_le_left.trans (sup_le (s.included c dc) (u.included c ac)))
    · exact ng (inf_le_right.trans (sup_le (s.included c dc) (v.included c bc)))
  have p := add_le_add (add_le_add (add_le_add u.demand.ge j) k) (t.pool_quota u v s hw)
  apply p.trans
  simp only [lpWeight,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun c _ => ordered_total (hw c) _ _ _ _)

theorem four_lower [FiniteDimensional K V] (u : LPRow w a X A) (v : LPRow w b X B)
    (s : LPRow w d X D) (t : LPRow w e X E) (hw : ∀ c, 0 ≤ w c) :
    fourRate A B D E ≤ ∑ c, w c := by
  have pa := v.order_quota s t u hw
  have pb := u.order_quota s t v hw
  have pd := u.order_quota v t s hw
  have pe := u.order_quota v s t hw
  rw [orderPrice_eq, ← base34 B D A E, ← base23 B A D E, ← base12 A B D E] at pa
  rw [orderPrice_eq, ← base34 A D B E, ← base23 A B D E] at pb
  rw [orderPrice_eq, ← base34 A B D E] at pd
  rw [orderPrice_eq] at pe
  have p := u.price_quota v s t hw
  rw [price_eq] at p
  unfold fourRate largestDefect
  rw [←le_sub_iff_add_le', max_le_iff, max_le_iff, max_le_iff, max_le_iff]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
  · linarith only [pa]
  · linarith only [pb]
  · linarith only [pd]
  · linarith only [pe]
  · linarith only [p]

end LPRow
end ExactStorage
end
