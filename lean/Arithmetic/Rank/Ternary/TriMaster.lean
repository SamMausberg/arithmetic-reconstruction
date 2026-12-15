import Arithmetic.Rank.Ternary.TriNear

/-!
# Master labels in a stable chart

The two directed values have exact one-sided supports. Bounds are
given separately for each copied coefficient and for the inverse
law at the hub. This keeps subsequent cancellations quantitative.
-/

namespace RankGap.Ternary.Stable.Cell

open Module Transfer Decoder

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {s : Split K V} {x y : Value s} {d e f : ℕ} {m : Cell K V d}

structure Row (m : Cell K V d) (x y : Value s) (e f : ℕ) : Prop where
  back : Near (m.c 0 * m.l 0) 1 f
  l1 : Near (m.l 1) (m.l 0 * x.pos) e
  c1 : Near (m.c 1) (x.neg * m.c 0) e
  l2 : Near (m.l 2) (m.l 0 * y.pos) e
  c2 : Near (m.c 2) (y.neg * m.c 0) e

def Master (m : Cell K V d) (s : Split K V) := m.C s 1 2 ∧ m.C s 2 1

def read (m : Cell K V d) (s : Split K V) : Value s where
  pos := m.c 0 * (m.l 1 * s.p)
  neg := (s.q * m.c 1) * m.l 0
  right := by rw [mul_assoc,mul_assoc,s.pp]
  left := by rw [←mul_assoc,←mul_assoc,s.qq]

variable [FiniteDimensional K V]

theorem make_row (a : Near (m.l 1) (m.l 0 * x.pos) e) (b : Near (m.c 1) (x.neg * m.c 0) e)
    (c : Near (m.l 2) (m.l 0 * y.pos) e) (u : Near (m.c 2) (y.neg * m.c 0) e) :
    m.Row x y e (d+4*e) :=
  ⟨pivot_swap ((diagonal m.diag (mix x a b) (mix y c u)).mono (by omega)),a,b,c,u⟩

namespace Master

theorem unit (h : m.Master s) : Near (m.l 0 * m.c 0) 1 (5*d) :=
  (diagonal m.diag (carry h.1.1 h.1.2) (carry h.2.1 h.2.2)).mono (by omega)

theorem row (h : m.Master s) : m.Row (m.read s) (m.read s) (7*d) (5*d) := by
  have a := h.unit.symm.right (m.l 1 * s.p)
  have b := h.unit.symm.left (s.q * m.c 1)
  rw [one_mul,mul_assoc (m.l 0)] at a
  rw [mul_one,←mul_assoc _ (m.l 0)] at b
  have p := h.2.1.right s.p
  have q := h.2.2.left s.q
  rw [mul_assoc,s.pp] at p
  rw [←mul_assoc,s.qq] at q
  exact ⟨pivot_swap h.unit,
    ((h.1.1.trans p).trans a).mono (by omega),
    ((h.1.2.trans q).trans b).mono (by omega),
    (h.2.1.trans a).mono (by omega),(h.2.2.trans b).mono (by omega)⟩

theorem zero (h : m.Master s) (blank : m.blank 1) :
    m.Row (Value.zero s) (Value.zero s) (7*d) (5*d) := by
  have a := h.2.1
  have b := h.2.2
  rw [blank.1,zero_mul] at a
  rw [blank.2,mul_zero] at b
  refine ⟨pivot_swap h.unit,?_,?_,?_,?_⟩
  · rw [blank.1,Value.zero,mul_zero]; exact (Near.refl _).mono (by omega)
  · rw [blank.2,Value.zero,zero_mul]; exact (Near.refl _).mono (by omega)
  · rw [Value.zero,mul_zero]; exact a.mono (by omega)
  · rw [Value.zero,zero_mul]; exact b.mono (by omega)

theorem one (h : m.Master s) (c : m.C s 1 0) :
    m.Row (Value.one s) (Value.one s) (7*d) (5*d) := by
  have p := c.1.right s.p
  have q := c.2.left s.q
  rw [mul_assoc,s.pp] at p
  rw [←mul_assoc,s.qq] at q
  exact ⟨pivot_swap h.unit,c.1.mono (by omega),c.2.mono (by omega),
    (h.2.1.trans p).mono (by omega),(h.2.2.trans q).mono (by omega)⟩

end Master
end
end RankGap.Ternary.Stable.Cell
