import Arithmetic.Rank.Ternary.TriBlocks

/-!
# One directed pair of operators per letter

The positive operator is right-supported on p, the other is left-supported
on q. These one-sided statements alone ensure the off-hub products vanish.
They also suffice to combine arithmetic via the transpose on the second
summand.
-/

namespace RankGap.Ternary

open Module Transfer Decoder

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[ext] structure Value (s : Split K V) where
  pos : End K V
  neg : End K V
  right : pos * s.p = pos
  left : s.q * neg = neg

namespace Value

variable {s : Split K V}

def zero (s : Split K V) : Value s := ⟨0,0,zero_mul _,mul_zero _⟩
def one (s : Split K V) : Value s := ⟨s.p,s.q,s.pp,s.qq⟩

theorem mixed (x y : Value s) : x.pos * y.neg = 0 := by
  calc
    _ = x.pos * s.p * (s.q * y.neg) := by rw [x.right,y.left]
    _ = 0 := by rw [mul_assoc,← mul_assoc s.p,s.pq,zero_mul,mul_zero]

def out (x : Value s) := s.join x.pos x.neg

@[simp] theorem zero_out : (zero s).out = 0 := s.join_zero

@[simp] theorem one_out : (one s).out = 1 := by
  have e := s.join_row 1 1
  rw [one_mul,mul_one,s.join_one] at e
  exact e

theorem add {x y z : Value s} (a : x.pos+y.pos=z.pos) (b : x.neg+y.neg=z.neg) :
    x.out + y.out = z.out := by
  unfold out
  rw [← a,← b]
  simp only [Split.join,mul_add,add_mul,map_add]
  abel

theorem mul {x y z : Value s} (a : x.pos*y.pos=z.pos) (b : y.neg*x.neg=z.neg) :
    x.out * y.out = z.out := by
  rw [out,out,out,s.join_mul,x.right,mul_assoc y.neg,x.left,a,b]

end Value

namespace Block

variable {s : Split K V} {m : Block K V} {x y : Value s}

/-- A row with hub 0 and two assigned values. -/
structure Row (m : Block K V) (x y : Value s) : Prop where
  id : m.l 0 * m.c 0 = 1
  back : m.c 0 * m.l 0 = 1
  l1 : m.l 1 = m.l 0 * x.pos
  c1 : m.c 1 = x.neg * m.c 0
  l2 : m.l 2 = m.l 0 * y.pos
  c2 : m.c 2 = y.neg * m.c 0

def Master (m : Block K V) (s : Split K V) := m.C s 1 2 ∧ m.C s 2 1

namespace Master

theorem left12 (h : m.Master s) : m.l 1 = m.l 2 := by
  rw [h.1.1,h.2.1,mul_assoc,s.pp]

theorem right12 (h : m.Master s) : m.c 1 = m.c 2 := by
  rw [h.1.2,h.2.2,← mul_assoc,s.qq]

theorem leftP (h : m.Master s) : m.l 1 * s.p = m.l 1 := by
  rw [h.1.1,mul_assoc,s.pp]

theorem rightQ (h : m.Master s) : s.q * m.c 1 = m.c 1 := by
  rw [h.1.2,← mul_assoc,s.qq]

theorem firstZero (h : m.Master s) : m.l 1 * m.c 1 = 0 := by
  rw [← h.leftP,← h.rightQ,mul_assoc,← mul_assoc s.p,s.pq,zero_mul,mul_zero]

theorem id (h : m.Master s) : m.l 0 * m.c 0 = 1 := by
  have e := m.diag
  rwa [← h.left12,← h.right12,h.firstZero,add_zero,add_zero] at e

def read (h : m.Master s) : Value s where
  pos := m.c 0 * m.l 1
  neg := m.c 1 * m.l 0
  right := by rw [mul_assoc,h.leftP]
  left := by rw [← mul_assoc,h.rightQ]

variable [FiniteDimensional K V]

theorem represents (h : m.Master s) : m.Row h.read h.read := by
  refine ⟨h.id,LinearMap.mul_eq_one_comm.mp h.id,?_,?_,?_,?_⟩
  all_goals simp only [read,← mul_assoc (m.l 0), mul_assoc (m.c 1),h.id,one_mul,mul_one]
  all_goals first | exact h.left12.symm | exact h.right12.symm

omit [FiniteDimensional K V] in
theorem read_zero (h : m.Master s) (b : m.blank 1) : h.read = Value.zero s := by
  apply Value.ext <;> simp [read,Value.zero,b.1,b.2]

theorem read_one (h : m.Master s) (b : m.C s 1 0) : h.read = Value.one s := by
  have g := LinearMap.mul_eq_one_comm.mp h.id
  apply Value.ext
  · change m.c 0 * m.l 1 = s.p
    rw [b.1,← mul_assoc,g,one_mul]
  · change m.c 1 * m.l 0 = s.q
    rw [b.2,mul_assoc,g,mul_one]

end Master

variable [FiniteDimensional K V]

theorem make_row (a : m.l 1 = m.l 0 * x.pos) (b : m.c 1 = x.neg * m.c 0)
    (c : m.l 2 = m.l 0 * y.pos) (d : m.c 2 = y.neg * m.c 0) :
    m.Row x y := by
  have id := m.diag
  rw [a,b,c,d,mul_assoc (m.l 0) x.pos,← mul_assoc x.pos,x.mixed,zero_mul,mul_zero,
      mul_assoc (m.l 0) y.pos,← mul_assoc y.pos,y.mixed,zero_mul,mul_zero,add_zero,add_zero] at id
  exact ⟨id,LinearMap.mul_eq_one_comm.mp id,a,b,c,d⟩

end Block
end
end RankGap.Ternary
