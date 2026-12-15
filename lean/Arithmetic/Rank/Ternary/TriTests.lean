import Arithmetic.Rank.Ternary.TriColumns

/-!
# Quantitative arithmetic after extracting both orientations

Errors on the opposite summand are transported by a rank-preserving
reversal. Costs are uniform in the number of letters and gates.
-/

namespace RankGap.Ternary.Stable

open Module Transfer Decoder

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {d : ℕ} {s : Split K V} {m u r : Cell K V d} {x y z : Value s}

theorem join_add (a : Near (x.pos+y.pos) z.pos d) (b : Near (x.neg+y.neg) z.neg d) :
    Near (x.out+y.out) z.out (d+d) := by
  have e : x.out+y.out = s.join (x.pos+y.pos) (x.neg+y.neg) := by
    simp only [Value.out,Split.join,mul_add,add_mul,map_add]
    abel
  rw [e]
  exact s.join_near a b

theorem join_mul (a : Near (x.pos*y.pos) z.pos d) (b : Near (y.neg*x.neg) z.neg d) :
    Near (x.out*y.out) z.out (d+d) := by
  rw [Value.out,Value.out,Value.out,s.join_mul,x.right,mul_assoc y.neg,x.left]
  exact s.join_near a b

namespace Cell

theorem add_test (t : m.Row (Value.zero s) y (17*d) (69*d))
    (g : m.apart r) (a : r.R s 2 1)
    (row : u.Row x z (17*d) (69*d)) (edge : u.apart r)
    (p : Near (s.p * y.pos) y.pos (17*d)) (q : Near (y.neg * s.q) y.neg (17*d)) :
    Near (x.out + y.out) z.out (914*d) := by
  obtain ⟨h,k⟩ := add_column t g a
  have id := pivot_swap (add_pivot a h k p q)
  obtain ⟨l,c⟩ := reduce_row row edge
  have l' := ((h.add (Near.refl _)).add (a.2.left z.pos)).symm.trans l
  have c' := ((k.add (Near.refl _)).add (a.1.right z.neg)).symm.trans c
  rw [mul_neg,←mul_assoc z.pos,z.right,add_comm (y.pos * _),←neg_mul,
    ←add_mul,←add_mul,←sub_eq_add_neg] at l'
  rw [neg_mul,mul_assoc (r.l 1) s.q,z.left,add_comm (_ * y.neg),←mul_neg,
    ←mul_add,←mul_add,←sub_eq_add_neg] at c'
  exact (join_add (difference (ann_right id l')) (difference (ann_left id c'))).mono (by omega)

theorem mul_test (t : m.Row y (Value.one s) (17*d) (69*d)) (g : m.apart r)
    (b : r.blank 0) (a : r.C s 0 2) (row : u.Row z x (17*d) (69*d)) (edge : u.apart r) :
    Near (x.out * y.out) z.out (424*d) := by
  obtain ⟨h,k⟩ := mul_column t g b a
  have id := pivot_swap (mul_pivot b a)
  obtain ⟨l,c⟩ := reduce_row row edge
  rw [b.2,zero_add] at l
  rw [b.1,zero_add] at c
  have l' := ((Near.refl _).add (h.left x.pos)).symm.trans l
  have c' := ((Near.refl _).add (k.right x.neg)).symm.trans c
  rw [mul_neg,←mul_assoc,←neg_mul,←add_mul,←sub_eq_add_neg] at l'
  rw [neg_mul,mul_assoc,←mul_neg,←mul_add,←sub_eq_add_neg] at c'
  exact (join_mul (difference (ann_right id l')).symm
    (difference (ann_left id c')).symm).mono (by omega)

end Cell
end RankGap.Ternary.Stable
