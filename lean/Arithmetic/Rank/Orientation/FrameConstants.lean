import Arithmetic.Rank.Orientation.RigCalibration
import Arithmetic.Rank.Fittings.TestKernel

/-!
# The four diagonal errors in a frame

In the compression to one axis two of the six ordered pairs disappear.
This accounts for the constants 94, 189 and 567 in Lemmas 106.2 and 106.3.
The estimates use rank over the given field, including characteristic two.
-/

namespace RankGap.Transfer.Window

open Module Label Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}
  [FiniteDimensional K W] (F : Window K V W d)

theorem four_corners (s : Axis) :
    Near (F.P s * (F.v u).P * F.P s) (signed s (F.P s)) (94*d) := by
  have first := (F.getU.left (F.P s)).right (F.P s)
  have z {i j k : Axis} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      Near (F.P s * F.D i j * F.P s) 0 (if s = k then 0 else 18*d) := by
    split
    · next h =>
        subst s
        rw [(F.outside_D ij jk ik).1, zero_mul]
        exact Near.refl _
    · exact Near.of_zero (F.D_diag ij jk ik s)
  have base : Near (F.P s * (F.P 0 + F.P 1 - F.P 2) * F.P s) (signed s (F.P s)) 0 :=
    by rw [F.signs]; exact Near.refl _
  have h₁ := base.add (z (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide))
  have h₂ := h₁.add (z (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide))
  have h₃ := h₂.add (z (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide))
  have h₄ := h₃.add (z (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide))
  have h₅ := h₄.sub (z (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide))
  have h₆ := h₅.sub (z (i:=2) (j:=1) (k:=0) (by decide) (by decide) (by decide))
  have mid : Near (F.P s * F.U₀ * F.P s) (signed s (F.P s)) (72*d) := by
    simp only [U₀,mul_add,mul_sub,add_mul,sub_mul]
    simp only [mul_add,mul_sub,add_mul,sub_mul,add_zero,sub_zero] at h₆
    apply h₆.mono
    have all : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases all s with rfl | rfl | rfl <;> simp [show (0 : Axis) ≠ 2 by decide,
      show (1 : Axis) ≠ 2 by decide, show (0 : Axis) ≠ 1 by decide,
      show (1 : Axis) ≠ 0 by decide, show (2 : Axis) ≠ 1 by decide,
      show (2 : Axis) ≠ 0 by decide] <;> omega
  exact (first.trans mid).mono (by omega)

variable [FiniteDimensional K V]

/-- One choice for each axis works for every column of every test. -/
theorem corrected_rows :
    ∃ e : Axis → V ≃ₗ[K] V, ∀ i,
      Near ((F.v u).L ∘ₗ (F.a i).Q) (e i).toLinearMap (94*d) := by
  refine Classical.axiomOfChoice (r := fun i (e : V ≃ₗ[K] V) =>
    Near ((F.v u).L ∘ₗ (F.a i).Q) e.toLinearMap (94*d)) ?_
  intro i
  let a := F.a i
  let q := a.L ∘ₗ (F.v u).Q
  let l := (F.v u).L ∘ₗ a.Q
  have h := corner_near a a (F.four_corners i)
  change Near (corner a a (a.P * (F.v u).P * a.P)) (corner a a (signed i a.P)) (94*d) at h
  rw [corner_right,corner_left] at h
  by_cases hi : i = 2
  · rw [signed, if_pos hi, corner_neg, corner_self] at h
    have hn : Near (q*l) (-1) (94*d) := h
    have g := hn.neg
    rw [← neg_mul, neg_neg] at g
    exact correct_left_inverse _ _ g
  · rw [signed, if_neg hi, corner_self] at h
    exact correct_left_inverse q l h

variable {D : Type*} [AddCommGroup D] [Module K D]

/-- X and Y are the two given coordinates and R is the spare component.
The remaining coordinates are zero. -/
theorem wire (e : Axis → V ≃ₗ[K] V)
    (he : ∀ i, Near ((F.v u).L ∘ₗ (F.a i).Q) (e i).toLinearMap (94*d))
    (i j : Axis) (X Y : D →ₗ[K] V) (R : D →ₗ[K] W) (hr : rk R ≤ d)
    (hz : (F.v u).P ∘ₗ ((F.a i).Q ∘ₗ X + (F.a j).Q ∘ₗ Y + R) = 0) :
    Near Y ((-((e j).symm.toLinearMap ∘ₗ (e i).toLinearMap)) ∘ₗ X) (189*d) := by
  let Z := (F.a i).Q ∘ₗ X + (F.a j).Q ∘ₗ Y + R
  have vanish : (F.v u).L ∘ₗ Z = 0 := by
    ext x
    have h := LinearMap.congr_fun hz x
    change (F.v u).Q ((F.v u).L (Z x)) = 0 at h
    simpa only [map_zero, Vertex.diag] using congrArg (F.v u).L h
  have rem : Near ((F.v u).L ∘ₗ R) 0 d := by
    simpa using (Near.of_zero hr).post (F.v u).L
  have h := (((he i).pre X).add ((he j).pre Y)).add rem
  simp only [Z, LinearMap.comp_add, ← LinearMap.comp_assoc] at vanish
  rw [vanish, add_zero] at h
  have est := h.symm.post (e j).symm.toLinearMap
  have eq : (e j).symm.toLinearMap ∘ₗ
      ((e i).toLinearMap ∘ₗ X + (e j).toLinearMap ∘ₗ Y) =
      Y - ((-((e j).symm.toLinearMap ∘ₗ (e i).toLinearMap)) ∘ₗ X) := by
    ext x
    simp [add_comm]
  rw [eq, LinearMap.comp_zero] at est
  exact est.to_zero.trans (by omega)

/-- After summing the wire errors for at most s slots, restrict to the
joint kernel of all three errors and the spare component. -/
theorem test_bound (s : ℕ) (a b c X Y Z : V →ₗ[K] V) (R : V →ₗ[K] D)
    (inj : ∀ x, X x = 0 → Y x = 0 → Z x = 0 → R x = 0 → x = 0)
    (h₁ : Near Y (a ∘ₗ X) (189*s*d))
    (h₂ : Near Z (b ∘ₗ Y) (189*s*d))
    (h₃ : Near Z (c ∘ₗ X) (189*s*d))
    (hr : rk R ≤ d) :
    Near c (b ∘ₗ a) ((567*s+1)*d) := by
  have h := RankGap.Selector.product_bound a b c X Y Z R inj
  unfold Near rk at *
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  simp only [Nat.mul_assoc] at h₁ h₂ h₃
  omega

end RankGap.Transfer.Window
