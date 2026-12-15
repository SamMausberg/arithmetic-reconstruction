import Arithmetic.Rank.Pairs.RankTwistBasic

/-!
The six coefficients of a matrix-valued polynomial modulo (x,y)³.
Evaluation is multiplicative on commuting pairs with all cubic words zero.
-/
noncomputable section
namespace RankTwist
open Matrix RankLoop Orbit.Radical
open scoped Kronecker

abbrev Coeff (K : Type) := Matrix (Fin 3) (Fin 3) K

structure Jet (K : Type) where
  c : Coeff K
  a : Coeff K
  b : Coeff K
  p : Coeff K
  q : Coeff K
  r : Coeff K

namespace Jet
variable {K D : Type} [Field K]

instance : Zero (Jet K) := ⟨⟨0,0,0,0,0,0⟩⟩
instance : One (Jet K) := ⟨⟨1,0,0,0,0,0⟩⟩
instance : Add (Jet K) := ⟨fun X Y =>
  ⟨X.c+Y.c,X.a+Y.a,X.b+Y.b,X.p+Y.p,X.q+Y.q,X.r+Y.r⟩⟩
instance : Sub (Jet K) := ⟨fun X Y =>
  ⟨X.c-Y.c,X.a-Y.a,X.b-Y.b,X.p-Y.p,X.q-Y.q,X.r-Y.r⟩⟩
instance : Mul (Jet K) := ⟨fun X Y =>
  ⟨X.c*Y.c,
   X.c*Y.a + X.a*Y.c,
   X.c*Y.b + X.b*Y.c,
   X.c*Y.p + X.a*Y.a + X.p*Y.c,
   X.c*Y.q + X.a*Y.b + X.b*Y.a + X.q*Y.c,
   X.c*Y.r + X.b*Y.b + X.r*Y.c⟩⟩

@[simp] theorem c_one : (1 : Jet K).c = 1 := rfl
@[simp] theorem c_add (X Y : Jet K) : (X+Y).c = X.c+Y.c := rfl
@[simp] theorem c_sub (X Y : Jet K) : (X-Y).c = X.c-Y.c := rfl
@[simp] theorem c_mul (X Y : Jet K) : (X*Y).c = X.c*Y.c := rfl
@[simp] theorem a_one : (1 : Jet K).a = 0 := rfl
@[simp] theorem a_add (X Y : Jet K) : (X+Y).a = X.a+Y.a := rfl
@[simp] theorem a_sub (X Y : Jet K) : (X-Y).a = X.a-Y.a := rfl
@[simp] theorem a_mul (X Y : Jet K) : (X*Y).a = X.c*Y.a+X.a*Y.c := rfl
@[simp] theorem b_one : (1 : Jet K).b = 0 := rfl
@[simp] theorem b_add (X Y : Jet K) : (X+Y).b = X.b+Y.b := rfl
@[simp] theorem b_sub (X Y : Jet K) : (X-Y).b = X.b-Y.b := rfl
@[simp] theorem b_mul (X Y : Jet K) : (X*Y).b = X.c*Y.b+X.b*Y.c := rfl

theorem product {X Y : Jet K} (hx : X.c = 0) (hy : Y.c = 0) :
    X * Y = ⟨0,0,0,X.a*Y.a,X.a*Y.b+X.b*Y.a,X.b*Y.b⟩ := by
  change Jet.mk _ _ _ _ _ _ = _
  simp [hx,hy]

variable [Fintype D] [DecidableEq D] (M : Pair D K)

def eval (X : Jet K) : Matrix (Fin 3 × D) (Fin 3 × D) K :=
  X.c ⊗ₖ (1 : Matrix D D K) + X.a ⊗ₖ M 0 + X.b ⊗ₖ M 1 +
    X.p ⊗ₖ (M 0 * M 0) + X.q ⊗ₖ (M 0 * M 1) + X.r ⊗ₖ (M 1 * M 1)

theorem eval_zero : eval M 0 = 0 := by
  change eval M ⟨0,0,0,0,0,0⟩ = _
  simp [eval]

theorem eval_one : eval M 1 = 1 := by
  change eval M ⟨1,0,0,0,0,0⟩ = _
  simp [eval]

theorem eval_add (X Y : Jet K) : eval M (X+Y) = eval M X + eval M Y := by
  change eval M ⟨X.c+Y.c,X.a+Y.a,X.b+Y.b,X.p+Y.p,X.q+Y.q,X.r+Y.r⟩ = _
  simp only [eval,add_kronecker]
  abel

theorem eval_sub (X Y : Jet K) : eval M (X-Y) = eval M X - eval M Y := by
  have hk (A B : Coeff K) (C : Matrix D D K) :
      (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by ext i j; simp [sub_mul]
  change eval M ⟨X.c-Y.c,X.a-Y.a,X.b-Y.b,X.p-Y.p,X.q-Y.q,X.r-Y.r⟩ = _
  simp only [eval,hk]
  abel

theorem eval_mul (hm : Relations M) (X Y : Jet K) :
    eval M (X*Y) = eval M X * eval M Y := by
  change eval M ⟨X.c*Y.c,X.c*Y.a+X.a*Y.c,X.c*Y.b+X.b*Y.c,
    X.c*Y.p+X.a*Y.a+X.p*Y.c,X.c*Y.q+X.a*Y.b+X.b*Y.a+X.q*Y.c,X.c*Y.r+X.b*Y.b+X.r*Y.c⟩ = _
  simp only [eval,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,add_kronecker]
  simp only [← Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one,hm.2,Matrix.zero_mul,
    kronecker_zero,add_zero]
  simp only [hm.1 1 0]
  abel

theorem cube_zero {X : Jet K} (h : X.c = 0) : X * X * X = 0 := by
  have h₂ : X * X = ⟨0,0,0,X.a*X.a,X.a*X.b+X.b*X.a,X.b*X.b⟩ := by
    change Jet.mk _ _ _ _ _ _ = _
    simp [h]
  rw [h₂]
  change Jet.mk _ _ _ _ _ _ = Jet.mk 0 0 0 0 0 0
  simp [h]

end Jet
end RankTwist
