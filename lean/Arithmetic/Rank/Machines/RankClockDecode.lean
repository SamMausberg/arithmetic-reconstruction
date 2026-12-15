import Arithmetic.Rank.Machines.RankClockLower
import Arithmetic.Rank.Profiles.NCPolyRank
import Mathlib.Tactic.DeriveFintype

/-!
Explicit polynomial equations for the scalar blocks of the clock. Each
two-input equation contributes the two columns obtained on the separate
inputs (x,0) and (0,x). A two-output map gives two rows per column.
-/

namespace RankClock.Polynomial
open NCPoly LinearMap Module
noncomputable section

inductive Letter where
  | A | P | H | Z | X | B | C | Q | D | L
  | S₀ | S₁ | I₀ | I₁ | U₀ | U₁ | J₀ | J₁
  | R₀₀ | R₀₁ | R₁₀ | R₁₁ | M₀₀ | M₀₁ | M₁₀ | M₁₁
  deriving DecidableEq, Fintype

inductive Failure where
  | kill | detect
  | start₀₀ | start₀₁ | start₁₀ | start₁₁
  | undo₀₀ | undo₀₁ | undo₁₀ | undo₁₁
  | active₀ | active₁ | clock₀ | clock₁
  | initX | initB | test | test'
  | stepX₀ | stepX₁ | stepB₀ | stepB₁
  | readUndo₀₀ | readUndo₀₁ | readUndo₁₀ | readUndo₁₁
  | readA₀ | readA₁ | readQ₀ | readQ₁ | readD₀ | readD₁
  | readClock₀₀ | readClock₀₁ | readClock₁₀ | readClock₁₁
  deriving DecidableEq, Fintype

def e : Letter → Expr Letter := Expr.var

def rel : Failure → Expr Letter
  | .kill => e .P * e .H
  | .detect => e .Z * e .H - (e .A - e .P)
  | .start₀₀ => e .I₀ * e .S₀ - e .P
  | .start₀₁ => e .I₀ * e .S₁
  | .start₁₀ => e .I₁ * e .S₀
  | .start₁₁ => e .I₁ * e .S₁ - e .P
  | .undo₀₀ => e .J₀ * e .U₀ - (e .A - e .P)
  | .undo₀₁ => e .J₀ * e .U₁
  | .undo₁₀ => e .J₁ * e .U₀
  | .undo₁₁ => e .J₁ * e .U₁ - (e .A - e .P)
  | .active₀ => e .A * e .U₀ - e .U₀
  | .active₁ => e .A * e .U₁ - e .U₁
  | .clock₀ => e .H * e .U₀ + e .U₀ - e .U₀ * e .H
  | .clock₁ => e .H * e .U₁ + e .U₁ - e .U₁ * e .H
  | .initX => e .X * e .P
  | .initB => e .B * e .P - e .P
  | .test => e .Q * e .X
  | .test' => e .C * e .X - (1 - e .Q)
  | .stepX₀ => e .X * e .J₀ - e .J₀ * (e .X - 1 + (e .H * (e .B * e .Q) + e .B * e .Q))
  | .stepX₁ => e .X * e .J₁ - e .J₁ * (e .X - 1 + (e .H * (e .B * e .Q) + e .B * e .Q))
  | .stepB₀ => e .B * e .J₀ - e .J₀ * (e .B + e .Q)
  | .stepB₁ => e .B * e .J₁ - e .J₁ * (e .B + e .Q)
  | .readUndo₀₀ => e .M₀₀ * e .R₀₀ + e .M₀₁ * e .R₁₀ - e .D
  | .readUndo₀₁ => e .M₀₀ * e .R₀₁ + e .M₀₁ * e .R₁₁
  | .readUndo₁₀ => e .M₁₀ * e .R₀₀ + e .M₁₁ * e .R₁₀
  | .readUndo₁₁ => e .M₁₀ * e .R₀₁ + e .M₁₁ * e .R₁₁ - e .D
  | .readA₀ => e .A * e .R₀₀ - e .R₀₀
  | .readA₁ => e .A * e .R₀₁ - e .R₀₁
  | .readQ₀ => e .Q * e .R₀₀ - e .R₀₀
  | .readQ₁ => e .Q * e .R₀₁ - e .R₀₁
  | .readD₀ => e .D * e .R₁₀ - e .R₁₀
  | .readD₁ => e .D * e .R₁₁ - e .R₁₁
  | .readClock₀₀ => e .H * e .R₀₀ - e .R₀₀ * e .L
  | .readClock₀₁ => e .H * e .R₀₁ - e .R₀₁ * e .L
  | .readClock₁₀ => e .L * e .R₁₀ - e .R₁₀ - e .R₁₀ * e .L
  | .readClock₁₁ => e .L * e .R₁₁ - e .R₁₁ - e .R₁₁ * e .L

def target : Bool → Expr Letter
  | false => e .D - 1
  | true => e .L

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def row (a b : End K W) : W × W →ₗ[K] W := a.coprod b
def col (a b : End K W) : W →ₗ[K] W × W := a.prod b
def square (a b c d : End K W) : End K (W × W) := (row a b).prod (row c d)

@[simp] theorem row_apply (a b : End K W) (x y : W) :
    row a b (x,y) = a x + b y := rfl

@[simp] theorem col_apply (a b : End K W) (x : W) :
    col a b x = (a x,b x) := rfl

@[simp] theorem square_apply (a b c d : End K W) (x y : W) :
    square a b c d (x,y) = (a x+b y,c x+d y) := rfl

set_option maxHeartbeats 2400000 in
def decode (V : Letter → End K W) : System K W where
  G := common rel V
  A := V .A
  P := V .P
  H := V .H
  Z := V .Z
  X := V .X
  B := V .B
  C := V .C
  Q := V .Q
  D := V .D
  L := V .L
  S := row (V .S₀) (V .S₁)
  S' := col (V .I₀) (V .I₁)
  U := row (V .U₀) (V .U₁)
  J := col (V .J₀) (V .J₁)
  R := square (V .R₀₀) (V .R₀₁) (V .R₁₀) (V .R₁₁)
  M := square (V .M₀₀) (V .M₀₁) (V .M₁₀) (V .M₁₁)
  kill x hx := (mem_common.mp hx) .kill
  detect x hx := by
    simpa [rel,e,End.mul_apply,sub_eq_zero] using (mem_common.mp hx) .detect
  start x hx y hy := by
    have h₁ := mem_common.mp hx .start₀₀
    have h₂ := mem_common.mp hy .start₀₁
    have h₃ := mem_common.mp hx .start₁₀
    have h₄ := mem_common.mp hy .start₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [map_add,h₁,h₂,h₃,h₄]
  undo x hx y hy := by
    have h₁ := mem_common.mp hx .undo₀₀
    have h₂ := mem_common.mp hy .undo₀₁
    have h₃ := mem_common.mp hx .undo₁₀
    have h₄ := mem_common.mp hy .undo₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [map_add,h₁,h₂,h₃,h₄]
  active x hx y hy := by
    have h₁ := mem_common.mp hx .active₀
    have h₂ := mem_common.mp hy .active₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  clock x hx y hy := by
    have h₁ := mem_common.mp hx .clock₀
    have h₂ := mem_common.mp hy .clock₁
    simp only [rel,e,eval_mul,eval_add,eval_sub,eval_var,LinearMap.add_apply,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    rw [row_apply,row_apply,map_add,add_add_add_comm,h₁,h₂]
  initX x hx := (mem_common.mp hx) .initX
  initB x hx := by
    simpa [rel,e,End.mul_apply,sub_eq_zero] using (mem_common.mp hx) .initB
  test x hx := (mem_common.mp hx) .test
  test' x hx := by
    simpa [rel,e,End.mul_apply,sub_eq_zero] using (mem_common.mp hx) .test'
  stepX x hx := by
    apply Prod.ext
    · simpa only [rel,e,eval_mul,eval_add,eval_sub,eval_one,eval_var,LinearMap.add_apply,
        LinearMap.sub_apply,End.mul_apply,End.one_apply,sub_eq_zero] using mem_common.mp hx .stepX₀
    · simpa only [rel,e,eval_mul,eval_add,eval_sub,eval_one,eval_var,LinearMap.add_apply,
        LinearMap.sub_apply,End.mul_apply,End.one_apply,sub_eq_zero] using mem_common.mp hx .stepX₁
  stepB x hx := by
    apply Prod.ext
    · simpa only [rel,e,eval_mul,eval_add,eval_sub,eval_var,LinearMap.add_apply,
        LinearMap.sub_apply,End.mul_apply,sub_eq_zero] using mem_common.mp hx .stepB₀
    · simpa only [rel,e,eval_mul,eval_add,eval_sub,eval_var,LinearMap.add_apply,
        LinearMap.sub_apply,End.mul_apply,sub_eq_zero] using mem_common.mp hx .stepB₁
  readUndo x hx y hy := by
    have h₁ := mem_common.mp hx .readUndo₀₀
    have h₂ := mem_common.mp hy .readUndo₀₁
    have h₃ := mem_common.mp hx .readUndo₁₀
    have h₄ := mem_common.mp hy .readUndo₁₁
    simp only [rel,e,eval_mul,eval_add,eval_sub,eval_var,LinearMap.add_apply,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp only [square_apply,map_add,Prod.mk.injEq]
    constructor
    · rw [add_add_add_comm,h₁,h₂,add_zero]
    · rw [add_add_add_comm,h₃,h₄,zero_add]
  readA x hx y hy := by
    have h₁ := mem_common.mp hx .readA₀
    have h₂ := mem_common.mp hy .readA₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readQ x hx y hy := by
    have h₁ := mem_common.mp hx .readQ₀
    have h₂ := mem_common.mp hy .readQ₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readD x hx y hy := by
    have h₁ := mem_common.mp hx .readD₀
    have h₂ := mem_common.mp hy .readD₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readClock x hx y hy := by
    have h₁ := mem_common.mp hx .readClock₀₀
    have h₂ := mem_common.mp hy .readClock₀₁
    have h₃ := mem_common.mp hx .readClock₁₀
    have h₄ := mem_common.mp hy .readClock₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,LinearMap.sub_apply,
      End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp only [square_apply,map_add,Prod.mk.injEq]
    constructor
    · rw [h₁,h₂]
    · rw [add_sub_add_comm,h₃,h₄]

theorem target_eq (V : Letter → End K W) :
    common target V = (decode V).reader 0 := by
  ext x
  rw [mem_common,System.reader,Submodule.mem_inf,mem_fixed,mem_eig,Nat.cast_zero,zero_smul]
  change (∀ i, eval V (target i) x = 0) ↔ V .D x = x ∧ V .L x = 0
  rw [Bool.forall_bool]
  simp [target,e,sub_eq_zero]

end
end RankClock.Polynomial
