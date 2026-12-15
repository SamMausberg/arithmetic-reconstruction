import Arithmetic.Arrangements.ExactSequences.VirtualCopies

/-! Matrix-valued certificates imply the original Hom inequality. -/
noncomputable section
namespace Virtual
open RankHom Module
variable {ι U V W Y P Q T : Type}
  [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [Fintype P] [Fintype Q]
  [Fintype T] [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq Y]
  [DecidableEq P] [DecidableEq Q] [DecidableEq T] {K : Type*} [Field K]

omit [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq T] in
@[simp] theorem unroll_mul (A : Matrix U V (Block T K)) (B : Matrix V W (Block T K)) :
    unroll (A * B) = unroll A * unroll B := by
  ext i j
  simp [unroll,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

omit [Fintype U] [Fintype V] [Fintype T] [DecidableEq U] [DecidableEq V] [DecidableEq T] in
@[simp] theorem unroll_add (A B : Matrix U V (Block T K)) :
    unroll (A + B) = unroll A + unroll B := rfl

omit [Fintype U] [Fintype T] in
@[simp] theorem unroll_one :
    unroll (1 : Matrix U U (Block T K)) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a = c <;> simp [unroll,Matrix.one_apply,h]

omit [Fintype U] [Fintype V] [Fintype T] [DecidableEq U] [DecidableEq V] [DecidableEq T] in
@[simp] theorem unroll_zero :
    unroll (0 : Matrix U V (Block T K)) = 0 := rfl

def Split.flat (S : Split U P W (Block T K)) :
    Split (U × T) (P × T) (W × T) K where
  s := unroll S.s
  l := unroll S.l
  j := unroll S.j
  t := unroll S.t
  ls := by simpa only [unroll_mul,unroll_one] using congrArg unroll S.ls
  jt := by simpa only [unroll_mul,unroll_one] using congrArg unroll S.jt
  js := by simpa only [unroll_mul,unroll_zero] using congrArg unroll S.js
  lt := by simpa only [unroll_mul,unroll_zero] using congrArg unroll S.lt
  total := by simpa only [unroll_add,unroll_mul,unroll_one] using congrArg unroll S.total

def flatten {A : ι → Matrix V U (Block T K)} {B : ι → Matrix Q P (Block T K)}
    {C : ι → Matrix Y W (Block T K)}
    (S : Sequence A B C) : Sequence (flat A) (flat B) (flat C) where
  src := S.src.flat
  tgt := S.tgt.flat
  inj i := by simpa only [unroll_mul] using congrArg unroll (S.inj i)
  proj i := by simpa only [unroll_mul] using congrArg unroll (S.proj i)

def HasAt (R : Type*) [Ring R] (s : Code) (k w v z y : ℕ) : Prop :=
  ∃ (D : Fin 3 → Matrix (Fin v) (Fin w) R) (Z : Fin 3 → Matrix (Fin y) (Fin z) R),
    Nonempty (Sequence D
      (plus D (plus (copies (Fin k) (coeff R s.1 s.2.1)) Z))
      (plus (copies (Fin k) (coeff R s.1 s.2.2)) Z))

def Stable (R : Type*) [Ring R] (s : Code) : Prop :=
  ∃ k w v z y : ℕ, 0 < k ∧ HasAt R s k w v z y

theorem block_order {s : Code} {t : ℕ} (ht : 0 < t)
    (h : Stable (Block (Fin t) K) s) : Dominates K s := by
  obtain ⟨k,w,v,z,y,hk,D,Z,⟨S⟩⟩ := h
  intro a b X
  have H := hom_bound (flatten S) X
  rw [add_dim, add_dim, add_dim, repeat_dim, repeat_dim, Fintype.card_fin,
    Fintype.card_fin] at H
  simp only [Nat.add_le_add_iff_left,Nat.add_le_add_iff_right] at H
  rw [coeff_cast, coeff_cast] at H
  exact Nat.le_of_mul_le_mul_left H (Nat.mul_pos hk ht)

end Virtual
