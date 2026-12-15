import Mathlib.Tactic.NoncommRing

/-!
This file verifies the exact algebraic step for the universal frame used
in the all-fields rank construction. It assumes the context sums, anchor
and R idempotence, and the indicated zero products. Their derivation from a
graph fitting, quantitative stability, and the rank constructions are separate.
Indexes 0,1,2 here correspond to 1,2,3 in the frame notation.
-/

namespace RankGap

abbrev Axis := Fin 3

/-- Relations used after a full-dimensional context sums to the identity. -/
structure Frame (R : Type*) [Ring R] where
  p : Axis → R
  r : Axis → Axis → R
  c : Axis → Axis → R
  b : Axis → R
  t : Axis → Axis → R
  u : R
  pid : ∀ i, p i * p i = p i
  po : ∀ i j, i ≠ j → p i * p j = 0
  rid : ∀ i j, i ≠ j → r i j * r i j = r i j
  psum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → p i + p j + p k = 1
  rsum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → p k + r i j + c j i = 1
  bsum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → b i + c j i + c k i = 1
  tsum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → t i j + b j + c k i = 1
  usum : u + t 2 0 + t 2 1 = 1
  first : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    r i j * r k j = 0 ∧ r i j * p k = 0 ∧ p i * r k j = 0
  second : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    b i * t k i = 0 ∧ b i * c k i = 0 ∧
    r i k * t k i = 0 ∧ r i k * c k i = 0

namespace Frame

variable {R : Type*} [Ring R] (F : Frame R)

def D (i j : Axis) := F.r i j - F.p i

theorem getC (i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.c j i = F.p j - F.D i j := by
  unfold D
  calc
    F.c j i = (F.p k + F.r i j + F.c j i) - F.p k - F.r i j := by abel
    _ = F.p j - (F.r i j - F.p i) := by
      rw [F.rsum i j k ij jk ik, ← F.psum i j k ij jk ik]
      abel

theorem getB (i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.b i = F.p i + F.D i j + F.D i k := by
  calc
    F.b i = (F.b i + F.c j i + F.c k i) - F.c j i - F.c k i := by abel
    _ = _ := by
      rw [F.bsum i j k ij jk ik, ← F.psum i j k ij jk ik,
        F.getC i j k ij jk ik, F.getC i k j ik jk.symm ij]
      abel

theorem getT (i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.t i j = F.p i - F.D j i + F.D i k - F.D j k := by
  calc
    F.t i j = (F.t i j + F.b j + F.c k i) - F.b j - F.c k i := by abel
    _ = _ := by
      rw [F.tsum i j k ij jk ik, ← F.psum i j k ij jk ik,
        F.getB j i k ij.symm ik jk, F.getC i k j ik jk.symm ij]
      abel

theorem getU :
    F.u = F.p 0 + F.p 1 - F.p 2 + F.D 0 1 + F.D 0 2 +
      F.D 1 0 + F.D 1 2 - F.D 2 0 - F.D 2 1 := by
  calc
    F.u = (F.u + F.t 2 0 + F.t 2 1) - F.t 2 0 - F.t 2 1 := by abel
    _ = _ := by
      rw [F.usum, ← F.psum 0 1 2 (by decide) (by decide) (by decide),
        F.getT 2 0 1 (by decide) (by decide) (by decide),
        F.getT 2 1 0 (by decide) (by decide) (by decide)]
      abel

theorem squareZero (i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.D i j * F.D i j = 0 := by
  have h₁ : F.D i j * F.D k j = 0 := by
    obtain ⟨a, b, c⟩ := F.first i j k ij jk ik
    unfold D
    rw [sub_mul, mul_sub, mul_sub, a, b, c, F.po i k ik]
    abel
  have h₂ : F.D i j * (F.D k j - F.D i j) = 0 := by
    have left : F.b i - F.r i k = F.D i j := by
      rw [F.getB i j k ij jk ik]
      unfold D
      abel
    have right : F.t k i - F.c k i = F.D k j - F.D i j := by
      rw [F.getT k i j ik.symm ij jk.symm, F.getC i k j ik jk.symm ij]
      abel
    obtain ⟨a, b, c, e⟩ := F.second i j k ij jk ik
    rw [← right, ← left, sub_mul, mul_sub, mul_sub, a, b, c, e]
    abel
  rw [mul_sub, h₁] at h₂
  exact (sub_eq_zero.mp h₂).symm

theorem offDiagonal (s i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.p s * F.D i j * F.p s = 0 := by
  have h : F.p i * F.D i j + F.D i j * F.p i = F.D i j := by
    calc
      _ = (F.p i + F.D i j) * (F.p i + F.D i j) -
          F.p i * F.p i - F.D i j * F.D i j := by noncomm_ring
      _ = _ := by
        have expand : F.p i + F.D i j = F.r i j := by unfold D; abel
        rw [expand, F.squareZero i j k ij jk ik, F.rid i j ij, F.pid i, sub_zero]
        rfl
  have hh := congrArg (fun x => F.p s * x * F.p s) h
  change F.p s * (F.p i * F.D i j + F.D i j * F.p i) * F.p s =
    F.p s * F.D i j * F.p s at hh
  rw [mul_add, add_mul, ← mul_assoc (F.p s) (F.p i),
    mul_assoc (F.p s) (F.D i j * F.p i), mul_assoc (F.D i j)] at hh
  by_cases si : s = i
  · subst s
    rw [F.pid, ← mul_assoc (F.p i) (F.D i j)] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  · rw [F.po s i si, F.po i s (Ne.symm si), zero_mul, zero_mul,
        mul_zero, mul_zero, zero_add] at hh
    exact hh.symm

theorem diagBlocks (s : Axis) :
    F.p s * F.u * F.p s =
      F.p s * F.p 0 * F.p s + F.p s * F.p 1 * F.p s - F.p s * F.p 2 * F.p s := by
  rw [F.getU]
  simp only [mul_add, mul_sub, add_mul, sub_mul,
    F.offDiagonal s 0 1 2 (by decide) (by decide) (by decide),
    F.offDiagonal s 0 2 1 (by decide) (by decide) (by decide),
    F.offDiagonal s 1 0 2 (by decide) (by decide) (by decide),
    F.offDiagonal s 1 2 0 (by decide) (by decide) (by decide),
    F.offDiagonal s 2 0 1 (by decide) (by decide) (by decide),
    F.offDiagonal s 2 1 0 (by decide) (by decide) (by decide), add_zero, sub_zero]

/-- The three selector coordinates are forced in any characteristic. -/
theorem selector :
    F.p 0 * F.u * F.p 0 = F.p 0 ∧
    F.p 1 * F.u * F.p 1 = F.p 1 ∧
    F.p 2 * F.u * F.p 2 = - F.p 2 := by
  rw [F.diagBlocks 0, F.diagBlocks 1, F.diagBlocks 2]
  simp only [F.pid, F.po 0 1 (by decide), F.po 0 2 (by decide),
    F.po 1 0 (by decide), F.po 1 2 (by decide), F.po 2 0 (by decide),
    F.po 2 1 (by decide), zero_mul, zero_add, add_zero, sub_zero, zero_sub,
    and_self]

end Frame
end RankGap
