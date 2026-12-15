import Arithmetic.Rank.Ternary.TriMaster
import Arithmetic.Rank.Ternary.TriReaders

/-!
# Copying directed coefficients at small rank cost

Each blank coordinate is exact. The link to C limits the contribution
of another coordinate to twice the local budget, giving a usable pivot.
-/

namespace RankGap.Ternary.Stable.Cell

open Module Transfer Decoder Block

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {d : ℕ} {s : Split K V} {m u r : Cell K V d} {x y : Value s}

theorem blank_C {i j : Axis} (b : r.blank i) (h : r.C s i j) :
    Near (r.l j * s.p) 0 d ∧ Near (s.q * r.c j) 0 d :=
  ⟨b.1 ▸ h.1.symm,b.2 ▸ h.2.symm⟩

theorem reduced {i j : Axis} (ij : other i j) (b : r.blank i) (h : m.apart r) :
    Near (m.l 0 * r.c 0 + m.l j * r.c j) 0 d ∧
    Near (r.l 0 * m.c 0 + r.l j * m.c j) 0 d := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simpa only [apart,dot,b.1,b.2,zero_mul,mul_zero,add_zero] using h

variable [FiniteDimensional K V]

theorem blank_prod {i j : Axis} (b : r.blank i) (h : r.C s i j) :
    Near (r.l j * r.c j) 0 (2*d) := by
  obtain ⟨a,c⟩ := blank_C b h
  have t := (a.right (r.c j)).add (c.left (r.l j))
  rw [zero_mul,mul_zero,zero_add,←mul_assoc (r.l j) s.q,←add_mul,←mul_add,
    s.pqsum,mul_one] at t
  exact t.mono (by omega)

theorem pivot {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0) :
    Near (r.l j * r.c j) 1 (3*d) := by
  have h : Near (r.l 0 * r.c 0 + r.l j * r.c j) 1 d := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simpa only [b.1,zero_mul,zero_add,add_zero] using r.diag
  have a := (blank_prod b c).symm.add (Near.refl (r.l j * r.c j))
  rw [zero_add] at a
  exact (a.trans h).mono (by omega)

theorem read_at {i j : Axis} (ij : other i j) (b : r.blank i)
    (h : m.Row x x (7*d) (5*d)) (g : m.apart r) :
    Near (r.c 0) (-(x.pos * r.c j)) (13*d) ∧
    Near (r.l 0) (-(r.l j * x.neg)) (13*d) := by
  have a : Near (m.l j) (m.l 0 * x.pos) (7*d) ∧
      Near (m.c j) (x.neg * m.c 0) (7*d) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.l2,h.c2⟩
    · exact ⟨h.l1,h.c1⟩
  obtain ⟨l,c⟩ := reduced ij b g
  have u := ((Near.refl (m.l 0 * r.c 0)).add (a.1.right (r.c j))).symm.trans l
  have v := ((Near.refl (r.l 0 * m.c 0)).add (a.2.left (r.l j))).symm.trans c
  rw [mul_assoc,←mul_add] at u
  rw [←mul_assoc,←add_mul] at v
  exact ⟨(zero_sum (ann_left h.back u)).mono (by omega),
    (zero_sum (ann_right h.back v)).mono (by omega)⟩

theorem copy {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0)
    (h : m.Row x x (7*d) (5*d)) (g : m.apart r) (a : u.apart r) :
    Near (u.l j) (u.l 0 * x.pos) (17*d) ∧
    Near (u.c j) (x.neg * u.c 0) (17*d) := by
  have id := pivot_swap (pivot ij b c)
  obtain ⟨r₁,r₂⟩ := read_at ij b h g
  obtain ⟨p,q⟩ := reduced ij b a
  have p' := ((r₁.left (u.l 0)).add (Near.refl _)).symm.trans p
  have q' := ((r₂.right (u.c 0)).add (Near.refl _)).symm.trans q
  rw [mul_neg,←mul_assoc,←neg_mul,←add_mul] at p'
  rw [neg_mul,mul_assoc,←mul_neg,←mul_add] at q'
  exact ⟨(opposite (ann_right id p')).symm.mono (by omega),
    (opposite (ann_left id q')).symm.mono (by omega)⟩

theorem support {i j : Axis} (ij : other i j) (b : r.blank i) (c : r.C s i 0)
    (h : m.Row x x (7*d) (5*d)) (g : m.apart r) :
    Near (s.p * x.pos) x.pos (17*d) ∧ Near (x.neg * s.q) x.neg (17*d) := by
  have id := pivot_swap (pivot ij b c)
  obtain ⟨l,k⟩ := read_at ij b h g
  obtain ⟨a,t⟩ := blank_C b c
  have u := ((l.left s.q).symm.trans t).neg
  have v := ((k.right s.p).symm.trans a).neg
  rw [mul_neg,←mul_assoc,neg_neg,neg_zero] at u
  rw [neg_mul,mul_assoc,neg_neg,neg_zero] at v
  have p := (Near.refl (s.p*x.pos)).add (ann_right id u).symm
  have q := (ann_left id v).symm.add (Near.refl (x.neg*s.q))
  rw [add_zero,←add_mul,s.pqsum,one_mul] at p
  rw [zero_add,←mul_add,s.pqsum,mul_one] at q
  exact ⟨p.mono (by omega),q.mono (by omega)⟩

theorem read_both {n t : Cell K V d}
    (h : m.Row x x (7*d) (5*d)) (k : n.Row y y (7*d) (5*d))
    (a : r.blank 2) (b : r.C s 2 0) (c : m.apart r)
    (e : t.blank 1) (f : t.C s 1 0) (l : n.apart t)
    (g : u.apart r) (j : u.apart t) : u.Row x y (17*d) (69*d) := by
  obtain ⟨l₁,c₁⟩ := copy (.inr ⟨rfl,rfl⟩) a b h c g
  obtain ⟨l₂,c₂⟩ := copy (.inl ⟨rfl,rfl⟩) e f k l j
  rw [show 69*d = d+4*(17*d) by omega]
  exact make_row l₁ c₁ l₂ c₂

end RankGap.Ternary.Stable.Cell
