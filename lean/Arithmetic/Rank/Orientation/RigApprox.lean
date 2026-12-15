import Arithmetic.Rank.Orientation.RigWindow

/-! Quantitative linear identities and nilpotence in a three-coordinate frame. -/

namespace RankGap.Transfer

open Module Label

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : ℕ}

theorem Near.to_zero {f : V →ₗ[K] W} (h : Near f 0 d) : rk f ≤ d := by
  simpa only [Near,sub_zero] using h

theorem Near.of_zero {f : V →ₗ[K] W} (h : rk f ≤ d) : Near f 0 d := by
  simpa only [Near,sub_zero] using h

theorem third_error [FiniteDimensional K W] {x y z s v w : End K W} {a b c : ℕ}
    (h : Near (x+y+z) s a) (hy : Near y v b) (hz : Near z w c) :
    Near x (s-v-w) (a+b+c) := by
  have e := (h.sub hy).sub hz
  rw [show x+y+z-y-z=x by abel] at e
  exact e

namespace Window

variable (F : Window K V W d)

def U₀ : End K W :=
  F.P 0 + F.P 1 - F.P 2 + F.D 0 1 + F.D 0 2 + F.D 1 0 + F.D 1 2 - F.D 2 0 - F.D 2 1

theorem DD {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.D i j * F.D k j = 0 := by
  obtain ⟨a,b',c'⟩ := F.first i j k ij jk ik
  unfold D
  rw [sub_mul,mul_sub,mul_sub,Vertex.P_zero a,F.P_zero ik]
  change 0 - (F.v (r i j)).P * (F.v (p k)).P -
    ((F.v (p i)).P * (F.v (r k j)).P - 0) = 0
  rw [Vertex.P_zero b',Vertex.P_zero c',sub_zero,sub_zero]

theorem outside_D {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.P k * F.D i j = 0 ∧ F.D i j * F.P k = 0 := by
  have h := (F.rc i j k ij jk ik).1
  unfold D
  rw [mul_sub,sub_mul,F.P_zero (Ne.symm ik),F.P_zero ik,sub_zero,sub_zero]
  exact ⟨Vertex.P_zero h.1,Vertex.P_zero h.2⟩

theorem D_id (i j : Axis) : F.P i * F.D i j + F.D i j * F.P i + F.D i j * F.D i j = F.D i j := by
  let r' := (F.v (r i j)).P
  have rr : r'*r'=r' := Vertex.P_id _
  change F.P i * (r'-F.P i) + (r'-F.P i)*F.P i + (r'-F.P i)*(r'-F.P i) = r'-F.P i
  simp only [mul_sub,sub_mul,rr,F.P_id]
  abel

variable [FiniteDimensional K W]

theorem getC {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.v (c j i)).P (F.P j - F.D i j) (2*d) := by
  have h := F.context (F.rc i j k ij jk ik)
  change Near (F.P k + (F.v (r i j)).P + (F.v (c j i)).P) F.S (2*d) at h
  unfold Near at *
  rw [← F.permute i j k ij jk ik] at h
  unfold D
  simpa only [show F.P k + (F.v (r i j)).P + (F.v (c j i)).P - (F.P i + F.P j + F.P k) =
    (F.v (c j i)).P - (F.P j - ((F.v (r i j)).P-F.P i)) by abel] using h

theorem getB {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.v (b i)).P (F.P i + F.D i j + F.D i k) (6*d) := by
  have h := third_error (F.context (F.bc i j k ij jk ik))
    (F.getC ij jk ik) (F.getC ik (Ne.symm jk) ij)
  rw [← F.permute i j k ij jk ik,
    show F.P i + F.P j + F.P k - (F.P j - F.D i j) - (F.P k - F.D i k) =
      F.P i + F.D i j + F.D i k by abel] at h
  exact h.mono (by omega)

theorem getT {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.v (t i j)).P (F.P i - F.D j i + F.D i k - F.D j k) (10*d) := by
  have h := third_error (F.context (F.tb i j k ij jk ik))
    (F.getB (Ne.symm ij) ik jk) (F.getC ik (Ne.symm jk) ij)
  rw [← F.permute i j k ij jk ik,
    show F.P i + F.P j + F.P k - (F.P j + F.D j i + F.D j k) - (F.P k - F.D i k) =
      F.P i - F.D j i + F.D i k - F.D j k by abel] at h
  exact h.mono (by omega)

theorem getU : Near (F.v u).P F.U₀ (22*d) := by
  have h := third_error (F.context F.ut)
    (F.getT (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide))
    (F.getT (i:=2) (j:=1) (k:=0) (by decide) (by decide) (by decide))
  rw [← F.permute 0 1 2 (by decide) (by decide) (by decide),
    show F.P 0 + F.P 1 + F.P 2 - (F.P 2 - F.D 0 2 + F.D 2 1 - F.D 0 1) -
      (F.P 2 - F.D 1 2 + F.D 2 0 - F.D 1 0) = F.U₀ by unfold U₀; abel] at h
  exact h.mono (by omega)

theorem D_square {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.D i j * F.D i j) ≤ 18*d := by
  have left := (F.getB ij jk ik).sub (Near.refl (F.v (r i k)).P)
  rw [show F.P i + F.D i j + F.D i k - (F.v (r i k)).P = F.D i j by unfold D; abel] at left
  have right := (F.getT (Ne.symm ik) ij (Ne.symm jk)).sub (F.getC ik (Ne.symm jk) ij)
  rw [show F.P k - F.D i k + F.D k j - F.D i j - (F.P k - F.D i k) =
    F.D k j - F.D i j by abel] at right
  have h := left.mul right
  obtain ⟨a,b',c',e⟩ := F.second i j k ij jk ik
  rw [sub_mul,mul_sub,mul_sub,Vertex.P_zero a,Vertex.P_zero b',
    Vertex.P_zero c',Vertex.P_zero e,sub_zero,sub_zero,mul_sub,F.DD ij jk ik,zero_sub] at h
  have cost := h.symm.to_zero
  rw [rk_neg] at cost
  omega

theorem D_diag {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (s : Axis) :
    rk (F.P s * F.D i j * F.P s) ≤ 18*d := by
  have main := congrArg (fun x => F.P s * x * F.P s) (F.D_id i j)
  have err : rk (F.P s * (F.D i j * F.D i j) * F.P s) ≤ 18*d :=
    (rk_mul_left _ _).trans ((rk_mul_right _ _).trans (F.D_square ij jk ik))
  dsimp only at main
  rw [mul_add,mul_add,add_mul,add_mul,← mul_assoc (F.P s) (F.P i),
    mul_assoc (F.P s) (F.D i j * F.P i), mul_assoc (F.D i j) (F.P i)] at main
  by_cases si : s = i
  · subst s
    rw [F.P_id, ← mul_assoc (F.P i) (F.D i j)] at main
    have neg : F.P i * (F.D i j * F.D i j) * F.P i = -(F.P i * F.D i j * F.P i) := by
      exact (neg_eq_iff_add_eq_zero.mpr
        (add_left_cancel ((add_assoc _ _ _).symm.trans (main.trans (add_zero _).symm)))).symm
    rw [neg,rk_neg] at err
    exact err
  · rw [F.P_zero si,F.P_zero (Ne.symm si),zero_mul,zero_mul,mul_zero,mul_zero,
        zero_add,zero_add] at main
    rw [← main]
    exact err

theorem D_cross {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.D i j * F.D i k + F.D i k * F.D i j) ≤ 18*d := by
  let B := F.P i + F.D i j + F.D i k
  have b' := F.getB ij jk ik
  have e : Near (B*B) B (6*d+(6*d+6*d)) := by
    have h := b'.symm.mul b'.symm
    rw [Vertex.P_id] at h
    exact (h.trans b').mono (by omega)
  have eq : B*B-B = F.D i j * F.D i k + F.D i k * F.D i j := by
    calc
      _ = (F.P i * F.P i - F.P i) +
          (F.P i * F.D i j + F.D i j * F.P i + F.D i j * F.D i j - F.D i j) +
          (F.P i * F.D i k + F.D i k * F.P i + F.D i k * F.D i k - F.D i k) +
          (F.D i j * F.D i k + F.D i k * F.D i j) := by unfold B; noncomm_ring
      _ = _ := by rw [F.P_id,F.D_id,F.D_id,sub_self,sub_self,sub_self,zero_add,zero_add,zero_add]
  rw [← eq]
  exact (e.mono (show 6*d+(6*d+6*d) ≤ 18*d by omega)).bound

end Window
end RankGap.Transfer
