import Arithmetic.Rank.Orientation.RigProducts

/-!
The same idempotent, up to uniform rank error, occurs in all six X
corners. This step only uses linear inequalities and is valid even when
the field has characteristic two.
-/

namespace RankGap.Transfer.Window

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}
  [FiniteDimensional K V] [FiniteDimensional K W] (F : Window K V W d)

theorem replace_Y_right {i j : Axis} (ij : i ≠ j) {x : End K V} {e : ℕ}
    (h : rk (x * F.Y i j) ≤ e) : Near x (x * F.X j i) (e+412*d) := by
  unfold Near
  rcases F.Y_signed ij with n | n
  · have z := (n.symm.left x).rank
    rw [mul_sub,mul_one] at z
    exact z.trans (Nat.add_le_add_right h _)
  · have z := (n.symm.left x).rank
    rw [mul_neg,rk_neg,mul_sub,mul_one] at z
    exact z.trans (Nat.add_le_add_right h _)

theorem replace_Y_left {i j : Axis} (ij : i ≠ j) {x : End K V} {e : ℕ}
    (h : rk (F.Y i j * x) ≤ e) : Near x (F.X j i * x) (e+412*d) := by
  unfold Near
  rcases F.Y_signed ij with n | n
  · have z := (n.symm.right x).rank
    rw [sub_mul,one_mul] at z
    exact z.trans (Nat.add_le_add_right h _)
  · have z := (n.symm.right x).rank
    rw [neg_mul,rk_neg,sub_mul,one_mul] at z
    exact z.trans (Nat.add_le_add_right h _)

theorem flip_X {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.X i j) (F.X j i) (1012*d) := by
  have a := F.replace_Y_right ij (F.XY ij jk ik)
  have b := F.replace_Y_left (Ne.symm ij) (F.YX (Ne.symm ij) ik jk)
  exact (a.trans b.symm).mono (by omega)

theorem square_X {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.X i j * F.X i j) (F.X i j) (1518*d) := by
  have a := F.replace_Y_right ij (F.XY ij jk ik)
  have b := (F.flip_X ij jk ik).left (F.X i j)
  exact (b.trans a.symm).mono (by omega)

theorem chain_X {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.X i j) (F.X j k) (1070*d) := by
  have a := F.replace_Y_right (Ne.symm jk) (F.XY_mixed ij jk ik)
  have b := F.replace_Y_left (Ne.symm ij) (F.YX_mixed (Ne.symm ij) ik jk)
  exact (a.trans b.symm).mono (by omega)

theorem auxiliary_X : Near (F.X 2 0) (F.X 2 1) (2082*d) := by
  have a := F.flip_X (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  have b := F.chain_X (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
  exact (a.trans b).mono (by omega)

theorem data_X : Near (F.X 0 1) (F.X 2 0) (1070*d) :=
  (F.chain_X (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)).symm

theorem data_Y : Near (F.Y 0 1) (1-F.X 2 0) (2494*d) := by
  have h := F.Y_data (i:=0) (j:=1) (by decide) (by decide) (by decide)
  have b := (F.flip_X (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide)).trans F.data_X
  exact (h.trans ((Near.refl _).sub b)).mono (by omega)

theorem auxiliary_square : Near (F.X 2 0 * F.X 2 0) (F.X 2 0) (1518*d) :=
  F.square_X (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)

end RankGap.Transfer.Window
