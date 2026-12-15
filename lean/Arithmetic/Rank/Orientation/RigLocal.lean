import Arithmetic.Rank.Orientation.RigCalibration

/-!
In calibrated coordinates the six directed differences have two significant
blocks X and Y. Reading the off-diagonal blocks of U gives a relation
between X in one direction and Y in the other, with explicit signs.
-/

namespace RankGap.Transfer.Window

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}
  [FiniteDimensional K V] [FiniteDimensional K W] (F : Window K V W d)

noncomputable def X (i j : Axis) :=
  corner (F.calibratedAxis i) (F.calibratedAxis j) (F.D i j)

noncomputable def Y (i j : Axis) :=
  corner (F.calibratedAxis j) (F.calibratedAxis i) (F.D i j)

theorem empty_P {i j : Axis} (ij : i ≠ j) (s : Axis) :
    corner (F.calibratedAxis i) (F.calibratedAxis j) (F.P s) = 0 := by
  by_cases si : s = i
  · subst s
    rw [← corner_right,F.calibrated_P,F.P_zero ij,corner_zero]
  · rw [← corner_left,F.calibrated_P,F.P_zero (Ne.symm si),corner_zero]

theorem empty_D {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (∀ s, corner (F.calibratedAxis k) (F.calibratedAxis s) (F.D i j) = 0) ∧
    (∀ s, corner (F.calibratedAxis s) (F.calibratedAxis k) (F.D i j) = 0) := by
  constructor
  · intro s
    rw [← corner_left,F.calibrated_P,(F.outside_D ij jk ik).1,corner_zero]
  · intro s
    rw [← corner_right,F.calibrated_P,(F.outside_D ij jk ik).2,corner_zero]

theorem U₀_off {i j : Axis} (ij : i ≠ j) :
    corner (F.calibratedAxis i) (F.calibratedAxis j) F.U₀ =
      signed i (F.X i j) + signed j (F.Y j i) := by
  have all : ∀ i j : Axis, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by decide
  obtain ⟨l01,r01⟩ := F.empty_D (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  obtain ⟨l02,r02⟩ := F.empty_D (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
  obtain ⟨l10,r10⟩ := F.empty_D (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide)
  obtain ⟨l12,r12⟩ := F.empty_D (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
  obtain ⟨l20,r20⟩ := F.empty_D (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  obtain ⟨l21,r21⟩ := F.empty_D (i:=2) (j:=1) (k:=0) (by decide) (by decide) (by decide)
  simp only [U₀,corner_add,corner_sub,F.empty_P ij,X,Y]
  rcases all i j ij with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [l01,r01,l02,r02,l10,r10,l12,r12,l20,r20,l21,r21,signed,sub_eq_add_neg] <;> abel

theorem XY_signed {i j : Axis} (ij : i ≠ j) :
    Near (signed i (F.X i j) + signed j (F.Y j i)) (signed i 1) (412*d) := by
  have h := corner_near (F.calibratedAxis i) (F.calibratedAxis j) F.getU
  rw [F.U₀_off ij] at h
  exact (h.symm.trans (F.calibrated_block i j)).mono (by omega)

theorem Y_data {i j : Axis} (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2) :
    Near (F.Y i j) (1-F.X j i) (412*d) := by
  have h := F.XY_signed (Ne.symm ij)
  simp only [signed,if_neg i2,if_neg j2] at h
  rw [Near,show F.Y i j - (1-F.X j i) = F.X j i + F.Y i j - 1 by abel]
  exact h

theorem XY_aux {i : Axis} (i2 : i ≠ 2) :
    Near (F.X 2 i - F.Y i 2) 1 (412*d) := by
  have h := (F.XY_signed (Ne.symm i2)).neg
  simp only [signed,if_neg i2,if_true,neg_add,neg_neg] at h
  rw [sub_eq_add_neg]
  exact h

theorem Y_signed {i j : Axis} (ij : i ≠ j) :
    Near (F.Y i j) (1-F.X j i) (412*d) ∨ Near (F.Y i j) (-(1-F.X j i)) (412*d) := by
  by_cases i2 : i = 2
  · subst i
    right
    have h := (F.XY_signed (Ne.symm ij)).neg
    simp only [signed,if_neg (Ne.symm ij),if_true,neg_add,neg_neg] at h
    rw [Near,show F.Y 2 j - -(1-F.X j 2) = -F.X j 2 + F.Y 2 j - -1 by abel]
    exact h
  by_cases j2 : j = 2
  · subst j
    right
    have h := F.XY_signed (Ne.symm ij)
    simp only [signed,if_neg ij,if_true] at h
    rw [Near,show F.Y i 2 - -(1-F.X 2 i) = -F.X 2 i + F.Y i 2 - -1 by abel]
    exact h
  exact Or.inl (F.Y_data ij i2 j2)

end RankGap.Transfer.Window
