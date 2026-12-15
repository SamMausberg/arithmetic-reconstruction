import Arithmetic.Rank.Comparisons.RankModTriple

/-! The modular group in its presentation by generators of orders three and two. -/
namespace RankMod
open RankLoop
variable {R : Type*} [Ring R] {D : Type} [DecidableEq D]

def cycle : Matrix (Triple D) (Triple D) R :=
  box 0 0 1 1 0 0 0 1 0

def flip (M : Pair D R) : Matrix (Triple D) (Triple D) R :=
  box (-1) (M 1) (1+M 0) 0 1 0 0 0 1

def encode (M : Pair D R) : Pair (Triple D) R :=
  fun t => if t = 0 then cycle else flip M

@[simp] theorem encode_zero (M : Pair D R) : encode M 0 = cycle := rfl
@[simp] theorem encode_one (M : Pair D R) : encode M 1 = flip M := rfl

variable [Fintype D]

def Modular (M : Pair D R) : Prop := M 0 ^ 3 = 1 ∧ M 1 ^ 2 = 1

theorem cycle_sq :
    (cycle : Matrix (Triple D) (Triple D) R) ^ 2 = box 0 1 0 0 0 1 1 0 0 := by
  simp [cycle,pow_two,box_mul]

theorem modular (M : Pair D R) : Modular (encode M) := by
  constructor
  · rw [encode_zero,pow_succ,cycle_sq]
    simp [cycle,box_mul,box_one]
  · simp [flip,pow_two,box_mul,box_one,add_assoc]

def lead (X : Pair D R) := (X 1 - 1) * X 0 ^ 2

def unpack (X : Pair D R) : Pair D R :=
  fun i => if i = 0 then lead X - 1 else (X 1 - 1) * X 0

@[simp] theorem unpack_zero (X : Pair D R) : unpack X 0 = lead X - 1 := rfl
@[simp] theorem unpack_one (X : Pair D R) : unpack X 1 = (X 1 - 1) * X 0 := rfl

omit [Fintype D] in
theorem flip_sub (M : Pair D R) :
    flip M - 1 = box (-1-1) (M 1) (1+M 0) 0 0 0 0 0 0 := by
  have hs : (1 : Matrix (Triple D) (Triple D) R) = box 1 0 0 0 1 0 0 0 1 :=
    box_one.symm
  rw [hs,flip,box_sub]
  simp

theorem lead_encode (M : Pair D R) :
    lead (encode M) = box (1+M 0) (-1-1) (M 1) 0 0 0 0 0 0 := by
  rw [lead,encode_zero,encode_one,flip_sub,cycle_sq]
  simp [box_mul]

theorem unpack_fst (M : Pair D R) :
    unpack (encode M) 0 = box (M 0) (-1-1) (M 1) 0 (-1) 0 0 0 (-1) := by
  have hs : (1 : Matrix (Triple D) (Triple D) R) = box 1 0 0 0 1 0 0 0 1 :=
    box_one.symm
  rw [unpack_zero,lead_encode,hs,box_sub]
  simp

theorem unpack_snd (M : Pair D R) :
    unpack (encode M) 1 = box (M 1) (1 + M 0) (-1-1) 0 0 0 0 0 0 := by
  rw [unpack_one,encode_one,flip_sub,encode_zero]
  simp [cycle,box_mul]

end RankMod
