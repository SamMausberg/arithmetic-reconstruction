import Arithmetic.Rank.Ternary.TriReaders

/-!
# Two bilinear operations on three axes

A row [1,x,z] against [y,1,-1] gives x+y=z. A row [1,z,x]
against [0,1,-y] gives xy=z. The columns are characterized by
one extra row each. The reverse forbidden product recovers the other
summand in opposite order.
-/
namespace RankGap.Ternary.Block

open Module Transfer Decoder

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {s : Split K V} {m u r : Block K V} {x y z : Value s}

theorem reduce_row (a : u.Row x y) (h : u.apart r) :
    r.c 0 + x.pos * r.c 1 + y.pos * r.c 2 = 0 ∧
    r.l 0 + r.l 1 * x.neg + r.l 2 * y.neg = 0 := by
  obtain ⟨left,right⟩ := h
  unfold dot at left right
  rw [a.l1,a.l2,mul_assoc,mul_assoc (u.l 0) y.pos,← mul_add,← mul_add] at left
  rw [a.c1,a.c2,← mul_assoc,← mul_assoc (r.l 2),← add_mul,← add_mul] at right
  exact ⟨kill_left a.back left,kill_right a.back right⟩

theorem add_column (t : m.Row (Value.zero s) y) (g : m.apart r) (a : r.R s 2 1) :
    r.c 0 = y.pos * r.c 1 ∧ r.l 0 = r.l 1 * y.neg := by
  obtain ⟨l,c⟩ := reduce_row t g
  change r.c 0 + 0*r.c 1 + y.pos*r.c 2 = 0 at l
  change r.l 0 + r.l 1*0 + r.l 2*y.neg = 0 at c
  rw [zero_mul,add_zero,a.2,mul_neg,← mul_assoc,y.right,← sub_eq_add_neg] at l
  rw [mul_zero,add_zero,a.1,neg_mul,mul_assoc,y.left,← sub_eq_add_neg] at c
  exact ⟨sub_eq_zero.mp l,sub_eq_zero.mp c⟩

theorem add_pivot (a : r.R s 2 1)
    (l : r.c 0 = y.pos * r.c 1) (c : r.l 0 = r.l 1 * y.neg)
    (p : s.p * y.pos = y.pos) (q : y.neg * s.q = y.neg) : r.l 1 * r.c 1 = 1 := by
  have mix : y.neg * y.pos = 0 := by
    rw [← q,← p,mul_assoc,← mul_assoc s.q,s.qp,zero_mul,mul_zero]
  have h := r.diag
  rw [l,c,mul_assoc (r.l 1) y.neg,← mul_assoc y.neg,mix,zero_mul,mul_zero,
      a.1,a.2,neg_mul_neg,mul_assoc (r.l 1) s.q,← mul_assoc s.q,s.qp,zero_mul,
      mul_zero,zero_add,add_zero] at h
  exact h

theorem mul_column (t : m.Row y (Value.one s)) (g : m.apart r)
    (b : r.blank 0) (a : r.C s 0 2) :
    r.c 2 = -(y.pos * r.c 1) ∧ r.l 2 = -(r.l 1 * y.neg) := by
  obtain ⟨l,c⟩ := reduce_row t g
  obtain ⟨q,p⟩ := blank_C b a
  have pr : s.p * r.c 2 = r.c 2 := by
    rw [← add_zero (s.p * _),← p,← add_mul,s.pqsum,one_mul]
  have qr : r.l 2 * s.q = r.l 2 := by
    rw [← zero_add (r.l 2 * _),← q,← mul_add,s.pqsum,mul_one]
  change r.c 0 + y.pos*r.c 1 + s.p*r.c 2 = 0 at l
  change r.l 0 + r.l 1*y.neg + r.l 2*s.q = 0 at c
  rw [b.2,zero_add,pr,add_comm] at l
  rw [b.1,zero_add,qr,add_comm] at c
  exact ⟨eq_neg_of_add_eq_zero_left l,eq_neg_of_add_eq_zero_left c⟩

variable [FiniteDimensional K V]

/-- Reading the master forces the remaining two support identities as well. -/
theorem read_support {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0)
    (h : m.Row x x) (g : m.apart r) :
    s.p * x.pos = x.pos ∧ x.neg * s.q = x.neg := by
  have id := LinearMap.mul_eq_one_comm.mp (pivot ij b c)
  obtain ⟨l,k⟩ := read_at ij b h g
  obtain ⟨a,d⟩ := blank_C b c
  rw [l,mul_neg,← mul_assoc,neg_eq_zero] at d
  rw [k,neg_mul,mul_assoc,neg_eq_zero] at a
  constructor
  · rw [← add_zero (s.p * _),← kill_right id d,← add_mul,s.pqsum,one_mul]
  · rw [← zero_add (x.neg * _),← kill_left id a,← mul_add,s.pqsum,mul_one]

theorem add_test (t : m.Row (Value.zero s) y) (g : m.apart r) (a : r.R s 2 1)
    (row : u.Row x z) (edge : u.apart r)
    (p : s.p * y.pos = y.pos) (q : y.neg * s.q = y.neg) :
    x.out + y.out = z.out := by
  obtain ⟨h,k⟩ := add_column t g a
  have id := LinearMap.mul_eq_one_comm.mp (add_pivot a h k p q)
  obtain ⟨l,c⟩ := reduce_row row edge
  rw [h,a.2,mul_neg,← mul_assoc z.pos,z.right,add_comm (y.pos * _),← neg_mul,
    ← add_mul,← add_mul] at l
  rw [k,a.1,neg_mul,mul_assoc (r.l 1) s.q,z.left,add_comm (_ * y.neg),← mul_neg,
    ← mul_add,← mul_add] at c
  apply Value.add
  · exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact kill_right id l)
  · exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact kill_left id c)

theorem mul_test (t : m.Row y (Value.one s)) (g : m.apart r)
    (b : r.blank 0) (a : r.C s 0 2)
    (row : u.Row z x) (edge : u.apart r) : x.out * y.out = z.out := by
  obtain ⟨h,k⟩ := mul_column t g b a
  have rr := r.diag
  rw [b.1,zero_mul,zero_add,blank_prod b a,add_zero] at rr
  have id := LinearMap.mul_eq_one_comm.mp rr
  obtain ⟨l,c⟩ := reduce_row row edge
  rw [b.2,zero_add,h,mul_neg,← mul_assoc,← neg_mul,← add_mul] at l
  rw [b.1,zero_add,k,neg_mul,mul_assoc,← mul_neg,← mul_add] at c
  apply Value.mul
  · symm; exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact kill_right id l)
  · symm; exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact kill_left id c)

end
end RankGap.Ternary.Block
