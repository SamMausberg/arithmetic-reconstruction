import Arithmetic.Rank.Orientation.RigLocal

/-!
A directed difference is within rank 38d of its two off-diagonal corners.
Thus its nilpotence and its mixed product equations give approximate
annihilation relations between the X and Y corners.
-/

namespace RankGap.Transfer

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

def cross (a b : Vertex K V W) (x y : End K V) : End K W :=
  (a.Q ∘ₗ x ∘ₗ b.L) + (b.Q ∘ₗ y ∘ₗ a.L)

theorem cross_corners (a b : Vertex K V W) (f : End K W) :
    cross a b (corner a b f) (corner b a f) = a.P * f * b.P + b.P * f * a.P := rfl

theorem cross_near [FiniteDimensional K W] [FiniteDimensional K V]
    (a b : Vertex K V W) {x y z w : End K V} {e : ℕ}
    (hx : Near x z d) (hy : Near y w e) :
    Near (cross a b x y) (cross a b z w) (d+e) :=
  ((hx.pre b.L).post a.Q).add ((hy.pre a.L).post b.Q)

theorem cross_flip (a b : Vertex K V W) (x y : End K V) :
    cross b a y x = cross a b x y := add_comm _ _

theorem cross_square {a b : Vertex K V W} (h : a.apart b) (x y : End K V) :
    corner a a (cross a b x y * cross a b x y) = x*y := by
  apply LinearMap.ext
  intro v
  have hab : ∀ v, a.L (b.Q v) = 0 := h.1
  have hba : ∀ v, b.L (a.Q v) = 0 := h.2
  simp [corner,cross,Vertex.diag,hab,hba]

theorem cross_adjacent {a b c : Vertex K V W} (h : a.apart b) (g : c.apart b)
    (x y z w : End K V) :
    corner a c (cross a b x y * cross b c z w) = x*z := by
  apply LinearMap.ext
  intro v
  have hab : ∀ v, a.L (b.Q v) = 0 := h.1
  have hbc : ∀ v, b.L (c.Q v) = 0 := g.2
  simp [corner,cross,Vertex.diag,hab,hbc]

theorem cross_reverse {a b c : Vertex K V W} (h : a.forbids c) (g : a.forbids b)
    (x y z w : End K V) :
    corner a c (cross b c z w * cross a b x y) = 0 := by
  apply LinearMap.ext
  intro v
  have hac : ∀ v, a.L (c.Q v) = 0 := h
  have hab : ∀ v, a.L (b.Q v) = 0 := g
  simp [corner,cross,hac,hab]

namespace Window

variable (F : Window K V W d)

theorem ext_D (i j : Axis) :
    F.E * F.D i j = 0 ∧ F.D i j * F.E = 0 := by
  rw [D,mul_sub,sub_mul]
  simp only [P,a,E,S,(F.outside _).1,(F.outside _).2,sub_self,and_self]

theorem H_D {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.H * F.D i j = (F.P i + F.P j) * F.D i j ∧
    F.D i j * F.H = F.D i j * (F.P i + F.P j) := by
  have eq : F.H = F.P i + F.P j + F.P k + F.E := by rw [F.permute i j k ij jk ik,E]; abel
  rw [eq,add_mul,add_mul _ (F.P k),mul_add,mul_add _ _ (F.P k),
    (F.ext_D i j).1,(F.ext_D i j).2,(F.outside_D ij jk ik).1,(F.outside_D ij jk ik).2]
  simp

variable [FiniteDimensional K W]

theorem D_expand {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.D i j) (F.P i * F.D i j * F.P j + F.P j * F.D i j * F.P i) (38*d) := by
  have n : Near 1 F.H d := F.gap
  have l := n.right (F.D i j)
  have r' := n.left (F.D i j)
  rw [one_mul,(F.H_D ij jk ik).1] at l
  rw [mul_one,(F.H_D ij jk ik).2] at r'
  have s := l.trans (r'.left (F.P i + F.P j))
  rw [← mul_assoc,add_mul,mul_add,add_mul,add_mul] at s
  have first := Near.of_zero (F.D_diag ij jk ik i)
  have last := Near.of_zero (F.D_diag ij jk ik j)
  have mid := (first.add (Near.refl (F.P j * F.D i j * F.P i))).add
    ((Near.refl (F.P i * F.D i j * F.P j)).add last)
  rw [zero_add,add_zero,add_comm (F.P j * F.D i j * F.P i) (F.P i * F.D i j * F.P j)] at mid
  exact (s.trans mid).mono (by omega)

theorem D_reconstruct {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    {a b : Vertex K V W} (ha : a.P = F.P i) (hb : b.P = F.P j) :
    Near (F.D i j) (cross a b (corner a b (F.D i j)) (corner b a (F.D i j))) (38*d) := by
  rw [cross_corners,ha,hb]
  exact F.D_expand ij jk ik

variable [FiniteDimensional K V]

noncomputable def cores (i j : Axis) :=
  cross (F.calibratedAxis i) (F.calibratedAxis j) (F.X i j) (F.Y i j)

theorem near_cores {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.cores i j) (F.D i j) (38*d) :=
  (F.D_reconstruct ij jk ik (F.calibrated_P i) (F.calibrated_P j)).symm

theorem calibrated_apart {i j : Axis} (ij : i ≠ j) :
    (F.calibratedAxis i).apart (F.calibratedAxis j) :=
  ⟨F.calibrated_off i j ij,F.calibrated_off j i (Ne.symm ij)⟩

theorem cores_square {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Near (F.cores i j * F.cores i j) 0 (94*d) := by
  have n := F.near_cores ij jk ik
  exact ((n.mul n).trans (Near.of_zero (F.D_square ij jk ik))).mono (by omega)

theorem XY {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.X i j * F.Y i j) ≤ 94*d := by
  have h := corner_near (F.calibratedAxis i) (F.calibratedAxis i) (F.cores_square ij jk ik)
  rw [cores,cross_square (F.calibrated_apart ij),corner_zero] at h
  exact h.to_zero

theorem YX {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.Y i j * F.X i j) ≤ 94*d := by
  have h := corner_near (F.calibratedAxis j) (F.calibratedAxis j) (F.cores_square ij jk ik)
  rw [cores,cross_flip,cross_square (F.calibrated_apart (Ne.symm ij)),corner_zero] at h
  exact h.to_zero

theorem XY_mixed {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.X i j * F.Y k j) ≤ 76*d := by
  have n := (F.near_cores ij jk ik).mul (F.near_cores (Ne.symm jk) (Ne.symm ij) (Ne.symm ik))
  rw [F.DD ij jk ik] at n
  have h := corner_near (F.calibratedAxis i) (F.calibratedAxis k) n
  rw [cores,cores,cross_flip (F.calibratedAxis j) (F.calibratedAxis k),
    cross_adjacent (F.calibrated_apart ij) (F.calibrated_apart (Ne.symm jk)),corner_zero] at h
  exact (h.mono (show 38*d+38*d ≤ 76*d by omega)).to_zero

theorem YX_mixed {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    rk (F.Y i j * F.X i k) ≤ 170*d := by
  have n := F.near_cores ij jk ik
  have m := F.near_cores ik (Ne.symm jk) ij
  have t := ((n.mul m).add (m.mul n)).trans (Near.of_zero (F.D_cross ij jk ik))
  have h := corner_near (F.calibratedAxis j) (F.calibratedAxis k) t
  rw [corner_add,cores,cores,cross_flip (F.calibratedAxis j) (F.calibratedAxis i),
    cross_adjacent (F.calibrated_apart (Ne.symm ij)) (F.calibrated_apart (Ne.symm ik)),
    cross_reverse (F.calibrated_off _ _ jk) (F.calibrated_off _ _ (Ne.symm ij)),
    add_zero,corner_zero] at h
  exact (h.mono (show 38*d+38*d+(38*d+38*d)+18*d ≤ 170*d by omega)).to_zero

end Window
end RankGap.Transfer
