import Arithmetic.Arrangements.ExactSequences.VirtualLaws

/-! The two splittings in an exact sequence give ten polynomial equations. -/
noncomputable section
namespace Virtual.Syntax
open Term Laws
variable {I J L : Shape} {R : Type*} [Ring R]

structure Frame (I J L : Shape) where
  s : Term J I
  l : Term I J
  j : Term L J
  t : Term J L

namespace Frame
def fresh (I J L : Shape) (a : ℕ) : Frame I J L :=
  ⟨var J I a, var I J (a+1), var L J (a+2), var J L (a+3)⟩

variable (F : Frame I J L) (x : Input) (V : ℕ → R)

def tests : Laws :=
  join (eqn (F.l.mul F.s) (one I)) <|
  join (eqn (F.j.mul F.t) (one L)) <|
  join (eqn (F.j.mul F.s) (zero L I)) <|
  join (eqn (F.l.mul F.t) (zero I L)) <|
  eqn ((F.s.mul F.l).add (F.t.mul F.j)) (one J)

def fits (Z : Split (I.ty x) (J.ty x) (L.ty x) R) :=
  F.s.read x V = Z.s ∧ F.l.read x V = Z.l ∧ F.j.read x V = Z.j ∧ F.t.read x V = Z.t

theorem works : F.tests.holds x V ↔ ∃ Z, F.fits x V Z := by
  simp only [tests,join_iff,eqn_iff,read_mul,read_one,read_zero,read_add]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨_,_,_,_,a,b,c,d,e⟩,rfl,rfl,rfl,rfl⟩
  · rintro ⟨Z,a,b,c,d⟩
    rw [a,b,c,d]
    exact ⟨Z.ls,Z.jt,Z.js,Z.lt,Z.total⟩

end Frame

variable (I J : Shape) (x : Input)
def put (A : Matrix (I.ty x) (J.ty x) R) : ℕ → ℕ → R :=
  Function.extend (I.code x) (fun i => Function.extend (J.code x) (A i) 0) 0

theorem put_apply (A : Matrix (I.ty x) (J.ty x) R) (i : I.ty x) (j : J.ty x) :
    put I J x A (I.code x i) (J.code x j) = A i j := by
  rw [put,(I.inj x).extend_apply,(J.inj x).extend_apply]

def bank (F : ℕ → ℕ → ℕ → R) (k : ℕ) :=
  F (Nat.unpair k).1 (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2

theorem placed (F : ℕ → ℕ → ℕ → R) (a : ℕ)
    {A : Matrix (I.ty x) (J.ty x) R} (h : F a = put I J x A) :
    (var I J a).read x (bank F) = A := by
  ext i j
  simp [bank,label,h,put_apply]

theorem placed_frame (L : Shape) (F : ℕ → ℕ → ℕ → R) (a : ℕ)
    (S : Split (I.ty x) (J.ty x) (L.ty x) R)
    (hs : F a = put J I x S.s) (hl : F (a+1) = put I J x S.l)
    (hj : F (a+2) = put L J x S.j) (ht : F (a+3) = put J L x S.t) :
    (Frame.fresh I J L a).fits x (bank F) S :=
  ⟨placed _ _ _ F _ hs,placed _ _ _ F _ hl,placed _ _ _ F _ hj,placed _ _ _ F _ ht⟩

end Virtual.Syntax
