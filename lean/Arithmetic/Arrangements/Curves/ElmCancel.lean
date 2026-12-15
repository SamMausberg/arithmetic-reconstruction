import Arithmetic.Arrangements.Curves.ElmQuadratic
import Arithmetic.Arrangements.Curves.ElmPoint

/-! A nonzero determinant ideal, even one obtained from a singular
summand, cannot absorb any positive power of the marked point. -/
noncomputable section
namespace Elm
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped nonZeroDivisors
variable {K : Type} [Field K] [Cubic K]
  {A B D L : Ideal (R K)} {a b : R K}

theorem trim (ha : a ≠ 0) (hd : D ≠ ⊥) (he : A * D ≤ Ideal.span {a} * D) :
    A ≤ Ideal.span {a} := by
  intro x hx
  apply Ideal.mem_span_singleton.mpr
  apply closed_ratio ha hd
  intro z hz
  obtain ⟨y,hy,h⟩ := Ideal.mem_span_singleton_mul.mp (he (Ideal.mul_mem_mul hx hz))
  exact ⟨y,hy,h.symm⟩

theorem trim_left (ha : a ≠ 0) (hd : D ≠ ⊥) (hb : B * L = Ideal.span {a})
    (he : A * D ≤ B * D) : A ≤ B := by
  have hf : A * L * D ≤ Ideal.span {a} * D := by
    rw [←hb,mul_right_comm A,mul_right_comm B]
    exact Ideal.mul_mono he le_rfl
  have hg := trim ha hd hf
  rw [←hb] at hg
  rw [← Ideal.span_singleton_mul_left_mono (I:=A) (J:=B) ha,←hb,mul_comm B L,
    ←mul_assoc,←mul_assoc]
  exact Ideal.mul_mono hg le_rfl

theorem nonzero (p : Dot K) : J p ≠ ⊥ := by
  intro he
  have h := (belongs p).1
  rw [he,Ideal.mem_bot] at h
  exact hne _ h

theorem cancel {p : Dot K} {k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : D ≠ ⊥)
    (h : Ideal.span {a} * D = Ideal.span {b} * (J p ^ k * D)) :
    Ideal.span {a} = Ideal.span {b} * J p ^ k := by
  rw [←mul_assoc] at h
  apply le_antisymm _ (trim ha hd h.ge)
  apply trim_left (L:=J p.flip ^ k) (mul_ne_zero hb (pow_ne_zero k (hne p.x))) hd _ h.le
  rw [mul_assoc,←mul_pow,mul_comm (J p),at_pair,Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton]

theorem torsion [DecidableEq K] {p : Dot K} {k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : Ideal.span {a} = Ideal.span {b} * J p ^ k) :
    k • p.pt = 0 := by
  apply (Point.toClass_eq_zero _).mp
  rw [map_nsmul,Dot.pt,Point.toClass_some]
  let u := XYIdeal' (ok p.h)
  have hu : ((u ^ k : (FractionalIdeal (R K)⁰ (FractionRing (R K)))ˣ) :
      FractionalIdeal (R K)⁰ (FractionRing (R K))) = ↑(J p ^ k) := by
    rw [Units.val_pow_eq_pow_val,FractionalIdeal.coeIdeal_pow]
    rfl
  have h : ClassGroup.mk (u ^ k) = 1 := by
    obtain ⟨w,hw,hw'⟩ := Ideal.mem_span_singleton_mul.mp
      ((Ideal.span_singleton_le_iff_mem _).mp he.le)
    rw [←hw',← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_right_inj hb] at he
    exact (ClassGroup.mk_eq_one_of_coe_ideal hu).mpr
      ⟨w,fun h => ha (hw'.symm.trans (by rw [h,mul_zero])),he.symm⟩
  rw [map_pow] at h
  exact congrArg Additive.ofMul h

theorem obstruction [DecidableEq K] {t : Dot K} {k : ℕ}
    (hd : D ≠ ⊥) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : Ideal.span {a} * D = Ideal.span {b} * (J t.flip ^ k * D)) : k • t.pt = 0 := by
  have h := torsion ha hb (cancel ha hb hd he)
  rwa [neg_pt,smul_neg,neg_eq_zero] at h

end Elm
