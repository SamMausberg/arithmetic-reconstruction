import Arithmetic.Arrangements.Curves.ElmCurve
import Mathlib.RingTheory.Noetherian.Basic

/-! Coordinates, evaluation, and divisibility by a vertical line. -/
noncomputable section
namespace Elm
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
variable {K : Type} [Field K] [Cubic K]

abbrev X₀ (K : Type) [Field K] [Cubic K] : R K := mk (E K) (C X)
abbrev Y₀ (K : Type) [Field K] [Cubic K] : R K := mk (E K) X
abbrev c (x : K) : R K := algebraMap K (R K) x
abbrev horiz (a : K) : R K := X₀ K - c a
abbrev vert (a : K) : R K := Y₀ K - c a
abbrev J (p : Dot K) : Ideal (R K) := XYIdeal (E K) p.x (C p.y)

theorem lineX (a : K) : XClass (E K) a = horiz a := by
  rw [XClass,map_sub,map_sub]; rfl

theorem lineY (a : K) : YClass (E K) (C a) = vert a := by
  rw [YClass,map_sub]; rfl

theorem span (p : Dot K) : J p = Ideal.span {horiz p.x,vert p.y} := by
  rw [J,XYIdeal,lineX,lineY]

theorem hne (x : K) : horiz x ≠ 0 := (lineX x) ▸ XClass_ne_zero (W' := E K) x
theorem vne (x : K) : vert x ≠ 0 := (lineY x) ▸ YClass_ne_zero (W' := E K) (C x)

theorem curve (K : Type) [Field K] [Cubic K] : Y₀ K ^ 2 = X₀ K ^ 3 + c (c₁ K) * X₀ K + c (c₀ K) := by
  have h := smul_basis_mul_Y (W' := E K) 0 1
  simp only [E,zero_smul,one_smul,zero_add,zero_mul,one_mul,map_zero,
    mul_zero,sub_zero,add_zero,smul,map_add,map_pow] at h
  simpa [X₀,Y₀,E,pow_two,sub_eq_add_neg] using h

instance finite_base (K : Type) [Field K] [Cubic K] : Module.Finite K[X] (R K) :=
  Module.Finite.of_basis (CoordinateRing.basis _)

theorem belongs (p : Dot K) : horiz p.x ∈ J p ∧ vert p.y ∈ J p := by
  rw [span]
  exact ⟨Ideal.subset_span (by simp),Ideal.subset_span (by simp)⟩

def equiv (p : Dot K) : (R K ⧸ J p) ≃ₐ[K] K :=
  quotientXYIdealEquiv (W' := E K) (y := C p.y) (x := p.x) (by
    simp [WeierstrassCurve.Affine.polynomial,E,p.h])

def ev (p : Dot K) : R K →ₐ[K] K :=
  (equiv p).toAlgHom.comp (Ideal.Quotient.mkₐ K (J p))

theorem vanishes (p : Dot K) (r : R K) : ev p r = 0 ↔ r ∈ J p := by
  change equiv p (Ideal.Quotient.mk _ r) = 0 ↔ _
  rw [← map_zero (equiv p),(equiv p).injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

@[simp] theorem ev_c (p : Dot K) (a : K) : ev p (c a) = a := (ev p).commutes _

@[simp] theorem ev_x (p : Dot K) : ev p (X₀ K) = p.x := by
  have h := (vanishes _ _).mpr (belongs p).1
  rw [horiz,map_sub,ev_c,sub_eq_zero] at h
  exact h

@[simp] theorem ev_y (p : Dot K) : ev p (Y₀ K) = p.y := by
  have h := (vanishes _ _).mpr (belongs p).2
  rw [vert,map_sub,ev_c,sub_eq_zero] at h
  exact h


theorem at_pair (p : Dot K) : J p.flip * J p = Ideal.span {horiz p.x} := by
  have h := XYIdeal_neg_mul (ok p.h)
  simpa only [J,Dot.flip,XIdeal,lineX,negY,show (E K).a₁ = 0 from rfl,
    show (E K).a₃ = 0 from rfl,zero_mul,sub_zero] using h

theorem div_of_two (p : Dot K) (hb : p.y ≠ 0) {r : R K}
    (h₁ : ev p r = 0) (h₂ : ev p.flip r = 0) : horiz p.x ∣ r := by
  have ha := (vanishes _ _).mp h₁
  have hc := (vanishes _ _).mp h₂
  have hm : vert p.flip.y*r - r*vert p.y ∈ J p.flip * J p :=
    Ideal.sub_mem _ (Ideal.mul_mem_mul (belongs p.flip).2 ha) (Ideal.mul_mem_mul hc (belongs p).2)
  rw [at_pair] at hm
  have he : vert p.flip.y*r - r*vert p.y = c (2*p.y)*r := by
    rw [vert,vert,flip_y,c,c,c,map_neg,map_mul,map_ofNat]; ring
  rw [he] at hm
  apply Ideal.mem_span_singleton.mp
  have ht := (Ideal.span {horiz p.x}).mul_mem_left (c (2*p.y)⁻¹) hm
  rw [←mul_assoc,c,c,←map_mul,inv_mul_cancel₀ (by simp [hb,not_two K]),map_one,one_mul] at ht
  exact ht

end Elm
