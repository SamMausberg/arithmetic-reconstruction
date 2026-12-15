import Arithmetic.Rank.Ternary.TriRelay

/-!
# Recovering the two column parameters

Both orientations of each calibration contact are used. No extra
coordinate is needed for calibrating the columns.
-/

namespace RankGap.Ternary.Stable.Cell

open Module Transfer Decoder

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {d : ℕ} {s : Split K V} {m u r : Cell K V d} {x y : Value s}

theorem reduce_row (a : u.Row x y (17*d) (69*d)) (h : u.apart r) :
    Near (r.c 0 + x.pos * r.c 1 + y.pos * r.c 2) 0 (104*d) ∧
    Near (r.l 0 + r.l 1 * x.neg + r.l 2 * y.neg) 0 (104*d) := by
  have l := (((Near.refl _).add (a.l1.right _)).add (a.l2.right _)).symm.trans
    (show Near (u.l 0 * r.c 0 + u.l 1 * r.c 1 + u.l 2 * r.c 2) 0 d from h.1)
  have c := (((Near.refl _).add (a.c1.left _)).add (a.c2.left _)).symm.trans
    (show Near (r.l 0 * u.c 0 + r.l 1 * u.c 1 + r.l 2 * u.c 2) 0 d from h.2)
  rw [mul_assoc,mul_assoc (u.l 0) y.pos,←mul_add,←mul_add] at l
  rw [←mul_assoc,←mul_assoc (r.l 2),←add_mul,←add_mul] at c
  exact ⟨(ann_left a.back l).mono (by omega),(ann_right a.back c).mono (by omega)⟩

theorem add_column (t : m.Row (Value.zero s) y (17*d) (69*d))
    (g : m.apart r) (a : r.R s 2 1) :
    Near (r.c 0) (y.pos * r.c 1) (105*d) ∧ Near (r.l 0) (r.l 1 * y.neg) (105*d) := by
  obtain ⟨l,c⟩ := reduce_row t g
  change Near (r.c 0 + 0*r.c 1 + y.pos*r.c 2) 0 _ at l
  change Near (r.l 0 + r.l 1*0 + r.l 2*y.neg) 0 _ at c
  rw [zero_mul,add_zero] at l
  rw [mul_zero,add_zero] at c
  have p := ((Near.refl _).add (a.2.left y.pos)).symm.trans l
  have q := ((Near.refl _).add (a.1.right y.neg)).symm.trans c
  rw [mul_neg,←mul_assoc,y.right,←sub_eq_add_neg] at p
  rw [neg_mul,mul_assoc,y.left,←sub_eq_add_neg] at q
  exact ⟨(difference p).mono (by omega),(difference q).mono (by omega)⟩

theorem add_pivot (a : r.R s 2 1)
    (l : Near (r.c 0) (y.pos * r.c 1) (105*d)) (c : Near (r.l 0) (r.l 1 * y.neg) (105*d))
    (p : Near (s.p * y.pos) y.pos (17*d)) (q : Near (y.neg * s.q) y.neg (17*d)) :
    Near (r.l 1 * r.c 1) 1 (247*d) := by
  have mix := q.symm.mul p.symm
  rw [mul_assoc,←mul_assoc s.q,s.qp,zero_mul,mul_zero] at mix
  have a₀ := c.mul l
  rw [mul_assoc (r.l 1) y.neg,←mul_assoc y.neg] at a₀
  have a₀' := a₀.trans ((mix.right (r.c 1)).left (r.l 1))
  rw [zero_mul,mul_zero] at a₀'
  have a₂ := a.1.mul a.2
  rw [neg_mul_neg,mul_assoc (r.l 1) s.q,←mul_assoc s.q,s.qp,zero_mul,mul_zero] at a₂
  have e := (a₀'.add (Near.refl (r.l 1 * r.c 1))).add a₂
  rw [zero_add,add_zero] at e
  exact (e.symm.trans r.diag).mono (by omega)

theorem mul_column (t : m.Row y (Value.one s) (17*d) (69*d))
    (g : m.apart r) (b : r.blank 0) (a : r.C s 0 2) :
    Near (r.c 2) (-(y.pos * r.c 1)) (105*d) ∧
    Near (r.l 2) (-(r.l 1 * y.neg)) (105*d) := by
  obtain ⟨l,c⟩ := reduce_row t g
  obtain ⟨q,p⟩ := blank_C b a
  have pr := (Near.refl (s.p*r.c 2)).add p.symm
  have qr := q.symm.add (Near.refl (r.l 2*s.q))
  rw [add_zero,←add_mul,s.pqsum,one_mul] at pr
  rw [zero_add,←mul_add,s.pqsum,mul_one] at qr
  change Near (r.c 0 + y.pos*r.c 1 + s.p*r.c 2) 0 _ at l
  change Near (r.l 0 + r.l 1*y.neg + r.l 2*s.q) 0 _ at c
  rw [b.2,zero_add,add_comm] at l
  rw [b.1,zero_add,add_comm] at c
  exact ⟨(pr.symm.trans (zero_sum l)).mono (by omega),
    (qr.symm.trans (zero_sum c)).mono (by omega)⟩

theorem mul_pivot (b : r.blank 0) (a : r.C s 0 2) :
    Near (r.l 1 * r.c 1) 1 (3*d) := by
  have h := r.diag
  rw [b.1,zero_mul,zero_add] at h
  have e := (Near.refl (r.l 1 * r.c 1)).add (blank_prod b a)
  rw [add_zero] at e
  exact (e.symm.trans h).mono (by omega)

end RankGap.Ternary.Stable.Cell
