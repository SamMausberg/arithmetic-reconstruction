import Arithmetic.Rank.Ternary.TriValues

/-!
# Copying a letter without an extra axis

For reader 1, coordinate 2 is blank. For reader 2, coordinate 1 is
blank. A contact with C from the blank coordinate forces the product on
coordinate 0 to vanish, making the reader's remaining pivot invertible.
Contact with its master and with an arbitrary row then copies the letter.
-/

namespace RankGap.Ternary.Block

open Module Transfer Decoder

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {s : Split K V} {m u r : Block K V} {x y : Value s}

theorem kill_left {a b z : End K V} (h : b*a=1) (g : a*z=0) : z=0 := by
  rw [← one_mul z,← h,mul_assoc,g,mul_zero]

theorem kill_right {a b z : End K V} (h : a*b=1) (g : z*a=0) : z=0 := by
  rw [← mul_one z,← h,← mul_assoc,g,zero_mul]

theorem blank_C {i j : Axis} (b : r.blank i) (h : r.C s i j) :
    r.l j * s.p = 0 ∧ s.q * r.c j = 0 :=
  ⟨h.1.symm.trans b.1,h.2.symm.trans b.2⟩

theorem blank_prod {i j : Axis} (b : r.blank i) (h : r.C s i j) :
    r.l j * r.c j = 0 := by
  obtain ⟨a,c⟩ := blank_C b h
  rw [← mul_one (r.l j),← s.pqsum,mul_add,a,zero_add,mul_assoc,c,mul_zero]

abbrev other (i j : Axis) := (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)

theorem reduced {i j : Axis} (ij : other i j) (b : r.blank i) (h : m.apart r) :
    m.l 0 * r.c 0 + m.l j * r.c j = 0 ∧ r.l 0 * m.c 0 + r.l j * m.c j = 0 := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simpa only [apart,dot,b.1,b.2,zero_mul,mul_zero,add_zero] using h

theorem pivot {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0) :
    r.l j * r.c j = 1 := by
  have h := r.diag
  rw [blank_prod b c,zero_add] at h
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simpa only [b.1,zero_mul,zero_add,add_zero] using h

theorem read_at {i j : Axis} (ij : other i j) (b : r.blank i)
    (h : m.Row x x) (g : m.apart r) :
    r.c 0 = -(x.pos * r.c j) ∧ r.l 0 = -(r.l j * x.neg) := by
  have a : m.l j = m.l 0 * x.pos ∧ m.c j = x.neg * m.c 0 := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.l2,h.c2⟩
    · exact ⟨h.l1,h.c1⟩
  obtain ⟨l,c⟩ := reduced ij b g
  rw [a.1,mul_assoc,← mul_add] at l
  rw [a.2,← mul_assoc,← add_mul] at c
  exact ⟨eq_neg_of_add_eq_zero_left (kill_left h.back l),
    eq_neg_of_add_eq_zero_left (kill_right h.back c)⟩

variable [FiniteDimensional K V]

theorem copy {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0)
    (h : m.Row x x) (g : m.apart r) (a : u.apart r) :
    u.l j = u.l 0 * x.pos ∧ u.c j = x.neg * u.c 0 := by
  have id := LinearMap.mul_eq_one_comm.mp (pivot ij b c)
  obtain ⟨r₁,r₂⟩ := read_at ij b h g
  obtain ⟨p,q⟩ := reduced ij b a
  rw [r₁,mul_neg,← mul_assoc,← neg_mul,← add_mul] at p
  rw [r₂,neg_mul,mul_assoc,← mul_neg,← mul_add] at q
  exact ⟨(neg_add_eq_zero.mp (kill_right id p)).symm,(neg_add_eq_zero.mp (kill_left id q)).symm⟩

theorem read_both {n t : Block K V}
    (h : m.Row x x) (k : n.Row y y)
    (a : r.blank 2) (b : r.C s 2 0) (c : m.apart r)
    (d : t.blank 1) (e : t.C s 1 0) (f : n.apart t)
    (g : u.apart r) (j : u.apart t) : u.Row x y := by
  obtain ⟨l₁,c₁⟩ := copy (.inr ⟨rfl,rfl⟩) a b h c g
  obtain ⟨l₂,c₂⟩ := copy (.inl ⟨rfl,rfl⟩) d e k f j
  exact make_row l₁ c₁ l₂ c₂

end
end RankGap.Ternary.Block
