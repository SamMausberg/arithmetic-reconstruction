import Arithmetic.Rank.Orientation.RigApprox

/-!
Choose coordinates on a single triple from the row components of U. The
bounds here use 130d for a diagonal compression, counting all six ordered
pairs. The local coordinates will be reconciled on overlaps later.
-/

namespace RankGap.Transfer

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

def corner (a b : Vertex K V W) (f : End K W) : End K V := a.L ∘ₗ f ∘ₗ b.Q

theorem corner_near [FiniteDimensional K W] (a b : Vertex K V W)
    {f g : End K W} (h : Near f g d) :
    Near (corner a b f) (corner a b g) d := (h.pre b.Q).post a.L

@[simp] theorem corner_zero (a b : Vertex K V W) : corner a b 0 = 0 := by
  simp [corner]

@[simp] theorem corner_add (a b : Vertex K V W) (f g : End K W) :
    corner a b (f+g) = corner a b f + corner a b g := by
  simp only [corner, LinearMap.add_comp, LinearMap.comp_add]

@[simp] theorem corner_sub (a b : Vertex K V W) (f g : End K W) :
    corner a b (f-g) = corner a b f - corner a b g := by
  simp only [corner, LinearMap.sub_comp, LinearMap.comp_sub]

@[simp] theorem corner_neg (a b : Vertex K V W) (f : End K W) :
    corner a b (-f) = -corner a b f := by
  apply LinearMap.ext
  intro x
  simp [corner]

@[simp] theorem corner_left (a b : Vertex K V W) (f : End K W) :
    corner a b (a.P*f) = corner a b f := by
  apply LinearMap.ext
  intro x
  simp [corner,Vertex.P,Vertex.diag]

@[simp] theorem corner_right (a b : Vertex K V W) (f : End K W) :
    corner a b (f*b.P) = corner a b f := by
  apply LinearMap.ext
  intro x
  simp [corner,Vertex.P,Vertex.diag]

@[simp] theorem corner_self (a : Vertex K V W) : corner a a a.P = 1 := by
  apply LinearMap.ext
  intro x
  simp [corner,Vertex.P,Vertex.diag]

theorem corner_mul (a b c : Vertex K V W) (f g : End K W) :
    corner a c (f*b.P*g) = corner a b f * corner b c g := rfl

def signed {M : Type*} [Neg M] (i : Axis) (x : M) := if i = 2 then -x else x

namespace Window

variable (F : Window K V W d)

theorem signs (s : Axis) :
    F.P s * (F.P 0 + F.P 1 - F.P 2) * F.P s = signed s (F.P s) := by
  have all : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases all s with rfl | rfl | rfl <;>
    simp [signed,mul_add,mul_sub,F.P_id,F.P_zero (show (0 : Axis) ≠ 1 by decide),
      F.P_zero (show (0 : Axis) ≠ 2 by decide),F.P_zero (show (1 : Axis) ≠ 0 by decide),
      F.P_zero (show (1 : Axis) ≠ 2 by decide),F.P_zero (show (2 : Axis) ≠ 0 by decide),
      F.P_zero (show (2 : Axis) ≠ 1 by decide)]

variable [FiniteDimensional K W]

theorem U_diag (s : Axis) :
    Near (F.P s * (F.v u).P * F.P s) (signed s (F.P s)) (130*d) := by
  have first := (F.getU.left (F.P s)).right (F.P s)
  have z {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      Near (F.P s * F.D i j * F.P s) 0 (18*d) :=
    Near.of_zero (F.D_diag ij jk ik s)
  have base : Near (F.P s * (F.P 0 + F.P 1 - F.P 2) * F.P s) (signed s (F.P s)) 0 :=
    by rw [F.signs]; exact Near.refl _
  have h₁ := base.add (z (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide))
  have h₂ := h₁.add (z (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide))
  have h₃ := h₂.add (z (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide))
  have h₄ := h₃.add (z (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide))
  have h₅ := h₄.sub (z (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide))
  have h₆ := h₅.sub (z (i:=2) (j:=1) (k:=0) (by decide) (by decide) (by decide))
  have mid : Near (F.P s * F.U₀ * F.P s) (signed s (F.P s)) (108*d) := by
    simp only [U₀,mul_add,mul_sub,add_mul,sub_mul] 
    simp only [mul_add,mul_sub,add_mul,sub_mul,add_zero,sub_zero] at h₆
    exact h₆.mono (by omega)
  exact (first.trans mid).mono (by omega)

theorem U_component (i : Axis) (a : Vertex K V W) (ha : a.P = F.P i) :
    Near (corner a a (F.v u).P) (signed i (1 : End K V)) (130*d) := by
  have h := corner_near a a (F.U_diag i)
  rw [← ha,corner_right,corner_left] at h
  by_cases i2 : i = 2
  · simpa only [signed,if_pos i2,corner_neg,corner_self] using h
  · simpa only [signed,if_neg i2,corner_self] using h

variable [FiniteDimensional K V]

theorem choose_row (i : Axis) :
    ∃ e : V ≃ₗ[K] V, Near ((F.v u).L ∘ₗ (F.a i).Q) e.toLinearMap (130*d) := by
  let q := (F.a i).L ∘ₗ (F.v u).Q
  let l := (F.v u).L ∘ₗ (F.a i).Q
  have h : Near (q*l) (signed i (1 : End K V)) (130*d) :=
    F.U_component i (F.a i) rfl
  by_cases i2 : i = 2
  · rw [signed,if_pos i2] at h
    have g := h.neg
    rw [← neg_mul,neg_neg] at g
    exact correct_left_inverse _ _ g
  · rw [signed,if_neg i2] at h
    exact correct_left_inverse _ _ h

noncomputable def pick (i : Axis) := (F.choose_row i).choose

noncomputable def calibratedAxis (i : Axis) := (F.a i).move (F.pick i).symm

theorem calibrated_off (i j : Axis) (h : i ≠ j) :
    (F.calibratedAxis i).forbids (F.calibratedAxis j) := by
  intro x
  change (F.pick i).symm.symm ((F.a i).L ((F.a j).Q ((F.pick j).symm x))) = 0
  have off : (F.a i).forbids (F.a j) := F.pp i j h
  rw [off,map_zero]

theorem calibrated_P (i : Axis) : (F.calibratedAxis i).P = F.P i := move_P _ _

theorem calibrated_row (i : Axis) :
    Near ((F.v u).L ∘ₗ (F.calibratedAxis i).Q) (1 : End K V) (130*d) := by
  have chosen : Near ((F.v u).L ∘ₗ (F.a i).Q) (F.pick i).toLinearMap (130*d) :=
    (F.choose_row i).choose_spec
  have near := chosen.pre (F.pick i).symm.toLinearMap
  have id : (F.pick i).toLinearMap ∘ₗ (F.pick i).symm.toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    exact (F.pick i).apply_symm_apply x
  rw [id] at near
  exact near

theorem calibrated_block (i j : Axis) :
    Near (corner (F.calibratedAxis i) (F.calibratedAxis j) (F.v u).P)
      (signed i (1 : End K V)) (390*d) := by
  let q := (F.calibratedAxis i).L ∘ₗ (F.v u).Q
  let l := fun a => (F.v u).L ∘ₗ (F.calibratedAxis a).Q
  have row (k : Axis) : Near (q*l k) q (130*d) := by
    have h := (F.calibrated_row k).left q
    rw [mul_one] at h
    exact h
  have diag : Near (q*l i) (signed i (1 : End K V)) (130*d) :=
    F.U_component i (F.calibratedAxis i) (F.calibrated_P i)
  exact ((row j).trans ((row i).symm.trans diag)).mono (by omega)

end Window
end RankGap.Transfer
