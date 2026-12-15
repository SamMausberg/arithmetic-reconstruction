import Mathlib.Computability.Reduce
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.Ring

/-!
A uniform countable coefficient system for the prime subfield of any
field. Codes are ratios of differences of natural numbers. A vanishing
denominator is read as one. All operations used in factorization tests
are primitive recursive with the characteristic as a fixed parameter.
-/
namespace RankUniversal.Coeff

abbrev Signed := ℕ × ℕ
abbrev Scalar := Signed × Signed

def plus (x y : Signed) : Signed := (x.1+y.1,x.2+y.2)
def neg (x : Signed) : Signed := (x.2,x.1)
def times (x y : Signed) : Signed := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)

def unit : Signed := (1,0)
def num (n : ℕ) : Scalar := ((n,0),unit)
def iszero (p : ℕ) (x : Signed) := x.1%p = x.2%p
instance (p : ℕ) (x : Signed) : Decidable (iszero p x) := Nat.decEq _ _

def den (p : ℕ) (x : Scalar) : Signed := if iszero p x.2 then unit else x.2

def add (p : ℕ) (x y : Scalar) : Scalar :=
  (plus (times x.1 (den p y)) (times y.1 (den p x)),times (den p x) (den p y))

def opp (x : Scalar) : Scalar := (neg x.1,x.2)

def mul (p : ℕ) (x y : Scalar) : Scalar :=
  (times x.1 y.1,times (den p x) (den p y))

def equal (p : ℕ) (x y : Scalar) :=
  iszero p (plus (times x.1 (den p y)) (neg (times y.1 (den p x))))

section Computability
open Primrec

theorem plus_prim : Primrec₂ plus :=
  ((nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))).to₂

theorem neg_prim : Primrec neg := snd.pair fst

theorem times_prim : Primrec₂ times :=
  ((nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
    (nat_mul.comp (snd.comp fst) (snd.comp snd))).pair
      (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
        (nat_mul.comp (snd.comp fst) (fst.comp snd)))).to₂

theorem num_prim : Primrec num := (Primrec.id.pair (const 0)).pair (const unit)

theorem iszero_prim (p : ℕ) : PrimrecPred (iszero p) :=
  Primrec.eq.comp (nat_mod.comp fst (const p)) (nat_mod.comp snd (const p))

theorem den_prim (p : ℕ) : Primrec (den p) :=
  Primrec.ite ((iszero_prim p).comp snd) (const unit) snd

theorem add_prim (p : ℕ) : Primrec₂ (add p) :=
  ((plus_prim.comp (times_prim.comp (fst.comp fst) ((den_prim p).comp snd))
    (times_prim.comp (fst.comp snd) ((den_prim p).comp fst))).pair
      (times_prim.comp ((den_prim p).comp fst) ((den_prim p).comp snd))).to₂

theorem opp_prim : Primrec opp := (neg_prim.comp fst).pair snd

theorem mul_prim (p : ℕ) : Primrec₂ (mul p) :=
  ((times_prim.comp (fst.comp fst) (fst.comp snd)).pair
    (times_prim.comp ((den_prim p).comp fst) ((den_prim p).comp snd))).to₂

theorem equal_prim (p : ℕ) : PrimrecRel (equal p) :=
  (iszero_prim p).comp (plus_prim.comp (times_prim.comp (fst.comp fst) ((den_prim p).comp snd))
    (neg_prim.comp (times_prim.comp (fst.comp snd) ((den_prim p).comp fst))))

end Computability

noncomputable section
variable (K : Type*) [Field K]
def signed (x : Signed) : K := (x.1:K) - x.2

local notation "p" => ringChar K

@[simp] theorem signed_unit : signed K unit = 1 := by simp [signed,unit]
@[simp] theorem signed_plus (x y : Signed) :
    signed K (plus x y) = signed K x + signed K y := by
  simp [signed,plus]
  ring

@[simp] theorem signed_times (x y : Signed) :
    signed K (times x y) = signed K x * signed K y := by
  simp [signed,times]
  ring

@[simp] theorem signed_neg (x : Signed) : signed K (neg x) = -signed K x := by
  simp [signed,neg]

theorem zero_iff (x : Signed) : iszero p x ↔ signed K x = 0 := by
  rw [signed,sub_eq_zero,CharP.natCast_eq_natCast K p]
  rfl

theorem den_nonzero (x : Scalar) : signed K (den p x) ≠ 0 := by
  unfold den
  split
  · simp
  next h => exact mt (zero_iff K _).mpr h

def val (x : Scalar) : K := signed K x.1 / signed K (den p x)

theorem val_pair (x y : Signed) (hy : signed K y ≠ 0) :
    val K (x,y) = signed K x / signed K y := by
  unfold val den
  rw [if_neg (mt (zero_iff K _).mp hy)]

@[simp] theorem val_num (n : ℕ) : val K (num n) = n := by
  rw [num,val_pair _ _ _ (by simp)]
  simp [signed,unit]

theorem val_opp (x : Scalar) : val K (opp x) = -val K x := by
  unfold val
  rw [show den p (opp x) = den p x from rfl]
  simp [opp,neg_div]

theorem val_mul (x y : Scalar) : val K (mul p x y) = val K x * val K y := by
  unfold mul
  rw [val_pair _ _ _ (by rw [signed_times]; exact mul_ne_zero (den_nonzero K _) (den_nonzero K _)),
    signed_times,signed_times,val,val,div_mul_div_comm]

theorem val_add (x y : Scalar) : val K (add p x y) = val K x + val K y := by
  unfold add
  rw [val_pair _ _ _ (by rw [signed_times]; exact mul_ne_zero (den_nonzero K _) (den_nonzero K _)),
    signed_plus,signed_times,signed_times,signed_times,val,val,
    div_add_div _ _ (den_nonzero K _) (den_nonzero K _),mul_comm (signed K y.1)]

theorem equal_iff (x y : Scalar) : equal p x y ↔ val K x = val K y := by
  rw [equal,zero_iff,signed_plus,signed_times,signed_neg,signed_times,← sub_eq_add_neg,sub_eq_zero,
    val,val,div_eq_div_iff (den_nonzero K _) (den_nonzero K _)]

def prime : Subfield K where
  carrier := Set.range (val K)
  one_mem' := ⟨num 1,by simp⟩
  zero_mem' := ⟨num 0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨add p x y,val_add K x y⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨mul p x y,val_mul K x y⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨opp x,val_opp K x⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : signed K x.1 = 0
    · refine ⟨num 0,?_⟩
      rw [val_num,val,hx,zero_div,inv_zero,Nat.cast_zero]
    · exact ⟨(den p x,x.1),by rw [val_pair _ _ _ hx,val,inv_div]⟩

def read (x : Scalar) : prime K := ⟨val K x,Set.mem_range_self _⟩

theorem onto : Function.Surjective (read K) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

@[simp] theorem read_num (n : ℕ) : read K (num n) = n := by
  apply Subtype.ext
  exact (val_num K n).trans (map_natCast (prime K).subtype n).symm

@[simp] theorem read_add (x y : Scalar) : read K (add p x y) = read K x + read K y :=
  Subtype.ext (val_add K x y)

@[simp] theorem read_mul (x y : Scalar) : read K (mul p x y) = read K x * read K y :=
  Subtype.ext (val_mul K x y)

@[simp] theorem read_opp (x : Scalar) : read K (opp x) = -read K x :=
  Subtype.ext (val_opp K x)

theorem read_equal (x y : Scalar) : equal p x y ↔ read K x = read K y := by
  rw [equal_iff,Subtype.ext_iff]
  rfl

end
end RankUniversal.Coeff
