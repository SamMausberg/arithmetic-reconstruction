import Arithmetic.Rank.Fields.RankPrimeExpressions

/-!
Decode a substitution into endomorphisms satisfying all the equations on
the kernel of the common residual column.
-/
namespace RankUniversal.Calendar.Polynomial
open NCPoly LinearMap Module
open RankClock.Polynomial (row col square square_apply)
noncomputable section

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]

set_option maxHeartbeats 4000000 in
def decode (p : Schedule ι) (X : Letter ι → End K W) : System p K W where
  G := common (rel p) X
  Z := X .Z
  Z' := X .Z'
  O := X .O
  Q := X .Q
  Q' := X .Q'
  A := X .A
  P := X .P
  H := X .H
  Y := X .Y
  F := X .F
  V := X .V
  D := X .D
  L := X .L
  T := X .T
  X i := X (.X i)
  B i := X (.B i)
  C i := X (.C i)
  S := row (X .S₀) (X .S₁)
  S' := col (X .I₀) (X .I₁)
  U := row (X .U₀) (X .U₁)
  J := col (X .J₀) (X .J₁)
  R := square (X .R₀₀) (X .R₀₁) (X .R₁₀) (X .R₁₁)
  M := square (X .M₀₀) (X .M₀₁) (X .M₁₀) (X .M₁₁)
  inv x hx := by
    have h₁ := mem_common.mp hx .inv
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  weightInv x hx := by
    have h₁ := mem_common.mp hx .weightInv
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  kill x hx := by
    have h₁ := mem_common.mp hx .kill
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  detect x hx := by
    have h₁ := mem_common.mp hx .detect
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  start x hx y hy := by
    have h₁ := mem_common.mp hx .start₀₀
    have h₂ := mem_common.mp hy .start₀₁
    have h₃ := mem_common.mp hx .start₁₀
    have h₄ := mem_common.mp hy .start₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]
  undo x hx y hy := by
    have h₁ := mem_common.mp hx .undo₀₀
    have h₂ := mem_common.mp hy .undo₀₁
    have h₃ := mem_common.mp hx .undo₁₀
    have h₄ := mem_common.mp hy .undo₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]
  active x hx y hy := by
    have h₁ := mem_common.mp hx .active₀
    have h₂ := mem_common.mp hy .active₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  clock x hx y hy := by
    have h₁ := mem_common.mp hx .clock₀
    have h₂ := mem_common.mp hy .clock₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  weightClock x hx y hy := by
    have h₁ := mem_common.mp hx .weightClock₀
    have h₂ := mem_common.mp hy .weightClock₁
    simp only [rel,e,eval_mul,eval_sub,eval_one,End.one_apply,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  init i x hx := by
    have h₁ := mem_common.mp hx (.init i)
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  test i x hx := by
    have h₁ := mem_common.mp hx (.test i)
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  test' i x hx := by
    have h₁ := mem_common.mp hx (.test' i)
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  step i x hx := by
    have h₁ := mem_common.mp hx (.step₀ i)
    have h₂ := mem_common.mp hx (.step₁ i)
    apply Prod.ext
    · simpa [rel,e,End.mul_apply,sub_eq_zero,eval_transition] using h₁
    · simpa [rel,e,End.mul_apply,sub_eq_zero,eval_transition] using h₂
  initO x hx := by
    have h₁ := mem_common.mp hx .initO
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  stepO x hx := by
    have h₁ := mem_common.mp hx .stepO₀
    have h₂ := mem_common.mp hx .stepO₁
    apply Prod.ext
    · simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
    · simpa [rel,e,End.mul_apply,sub_eq_zero] using h₂
  hitO x hx := by
    have h₁ := mem_common.mp hx .hitO
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  missO x hx := by
    have h₁ := mem_common.mp hx .missO
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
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
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readFirst x hx y hy := by
    have h₁ := mem_common.mp hx .readFirst₀
    have h₂ := mem_common.mp hy .readFirst₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readSecond x hx y hy := by
    have h₁ := mem_common.mp hx .readSecond₀
    have h₂ := mem_common.mp hy .readSecond₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readD x hx y hy := by
    have h₁ := mem_common.mp hx .readD₀
    have h₂ := mem_common.mp hy .readD₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  readClock x hx y hy := by
    have h₁ := mem_common.mp hx .readClock₀₀
    have h₂ := mem_common.mp hy .readClock₀₁
    have h₃ := mem_common.mp hx .readClock₁₀
    have h₄ := mem_common.mp hy .readClock₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]
  readWeight x hx y hy := by
    have h₁ := mem_common.mp hx .readWeight₀₀
    have h₂ := mem_common.mp hy .readWeight₀₁
    have h₃ := mem_common.mp hx .readWeight₁₀
    have h₄ := mem_common.mp hy .readWeight₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_one,End.one_apply,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]
  commP x hx := by
    have h₁ := mem_common.mp hx .commP
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  commB i x hx := by
    have h₁ := mem_common.mp hx (.commB i)
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  commU x hx y hy := by
    have h₁ := mem_common.mp hx .commU₀
    have h₂ := mem_common.mp hy .commU₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  commF x hx y hy := by
    have h₁ := mem_common.mp hx .commF₀
    have h₂ := mem_common.mp hy .commF₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂
    simp [h₁,h₂]
  commJ x hx := by
    have h₁ := mem_common.mp hx .commJ₀
    have h₂ := mem_common.mp hx .commJ₁
    apply Prod.ext
    · simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
    · simpa [rel,e,End.mul_apply,sub_eq_zero] using h₂
  commT x hx := by
    have h₁ := mem_common.mp hx .commT
    simpa [rel,e,End.mul_apply,sub_eq_zero] using h₁
  commR x hx y hy := by
    have h₁ := mem_common.mp hx .commR₀₀
    have h₂ := mem_common.mp hy .commR₀₁
    have h₃ := mem_common.mp hx .commR₁₀
    have h₄ := mem_common.mp hy .commR₁₁
    simp only [rel,e,eval_mul,eval_sub,eval_var,
      LinearMap.sub_apply,End.mul_apply,sub_eq_zero] at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]

theorem target_eq (p : Schedule ι) (X : Letter ι → End K W) :
    common target X = (decode p X).reader 0 := by
  ext x
  simp only [mem_common,System.reader,Submodule.mem_inf,RankClock.mem_fixed,mem_agree,
    pow_zero,End.one_apply,weight]
  change (∀ i, eval X (target i) x = 0) ↔ (X .D x = x ∧ X .L x = x) ∧ X .T x = x
  simp [Option.forall,Bool.forall_bool,target,e,sub_eq_zero,and_assoc]

end
end RankUniversal.Calendar.Polynomial
