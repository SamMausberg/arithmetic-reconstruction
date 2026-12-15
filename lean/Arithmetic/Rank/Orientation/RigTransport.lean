import Arithmetic.Rank.Orientation.RigAgreement

/-!
To glue the local coordinates we first move all three axes of a window
back to the fixed coordinates on axis 2. Its auxiliary-to-data blocks then
determine the same two data coordinate maps on every overlapping window,
up to a controlled rank error.
-/

namespace RankGap.Transfer

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

def twist (e : V ≃ₗ[K] V) (x : End K V) : End K V :=
  e.symm.toLinearMap ∘ₗ x ∘ₗ e.toLinearMap

@[simp] theorem twist_one (e : V ≃ₗ[K] V) : twist e 1 = 1 := by
  apply LinearMap.ext
  intro x
  simp [twist]

@[simp] theorem twist_sub (e : V ≃ₗ[K] V) (x y : End K V) :
    twist e (x-y) = twist e x - twist e y := by
  simp only [twist,LinearMap.comp_sub,LinearMap.sub_comp]

@[simp] theorem twist_mul (e : V ≃ₗ[K] V) (x y : End K V) :
    twist e (x*y) = twist e x * twist e y := by
  apply LinearMap.ext
  intro v
  simp [twist]

variable [FiniteDimensional K V]

theorem twist_near (e : V ≃ₗ[K] V) {x y : End K V} (h : Near x y d) :
    Near (twist e x) (twist e y) d := (h.pre e.toLinearMap).post e.symm.toLinearMap

theorem near_equiv_inv {f g : V ≃ₗ[K] V} (h : Near f.toLinearMap g.toLinearMap d) :
    Near f.symm.toLinearMap g.symm.toLinearMap d := by
  have n := (h.symm.pre f.symm.toLinearMap).post g.symm.toLinearMap
  have l : g.symm.toLinearMap ∘ₗ g.toLinearMap ∘ₗ f.symm.toLinearMap = f.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp
  have r' : g.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ f.symm.toLinearMap = g.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp
  rwa [l,r'] at n

theorem corner_move_near (a b : Vertex K V W) (x : End K W)
    {f g f' g' : V ≃ₗ[K] V} {e : ℕ}
    (h : Near f.toLinearMap g.toLinearMap d)
    (k : Near f'.toLinearMap g'.toLinearMap e) :
    Near (corner (a.move f.symm) (b.move f'.symm) x)
      (corner (a.move g.symm) (b.move g'.symm) x) (d+e) := by
  have s := h.comp ((near_equiv_inv k).post (corner a b x))
  exact s

namespace Window

variable [FiniteDimensional K W] (F : Window K V W d)

/-- Local identification of each axis with the fixed auxiliary axis. -/
noncomputable def ident (i : Axis) := (F.pick i).trans (F.pick 2).symm

theorem ident_two : F.ident 2 = LinearEquiv.refl K V := by
  ext x
  simp [ident]

theorem ident_read {i : Axis} (i2 : i ≠ 2) :
    Near (F.ident i).toLinearMap (corner (F.a 2) (F.a i) (F.D 2 i - F.D i 2)) (412*d) := by
  have h := ((F.XY_aux i2).symm.pre (F.pick i).toLinearMap).post (F.pick 2).symm.toLinearMap
  have eq :
      (F.pick 2).symm.toLinearMap ∘ₗ (F.X 2 i - F.Y i 2) ∘ₗ (F.pick i).toLinearMap =
      corner (F.a 2) (F.a i) (F.D 2 i - F.D i 2) := by
    apply LinearMap.ext
    intro x
    simp [X,Y,corner,calibratedAxis,move]
  rw [eq] at h
  exact h

theorem twist_corner (i j : Axis) (x : End K W) :
    twist (F.pick 2) (corner (F.calibratedAxis i) (F.calibratedAxis j) x) =
      corner ((F.a i).move (F.ident i).symm) ((F.a j).move (F.ident j).symm) x := rfl

theorem twist_match (i j : Axis) (x : End K W) {f g : V ≃ₗ[K] V}
    (a : Near (F.ident i).toLinearMap f.toLinearMap (824*d))
    (b : Near (F.ident j).toLinearMap g.toLinearMap (824*d)) :
    Near (twist (F.pick 2) (corner (F.calibratedAxis i) (F.calibratedAxis j) x))
      (corner ((F.a i).move f.symm) ((F.a j).move g.symm) x) (1648*d) := by
  rw [F.twist_corner]
  exact (corner_move_near _ _ _ a b).mono (by omega)

end Window
end RankGap.Transfer
