import Arithmetic.Arrangements.Curves.ElmCycle

/-! The obstruction adds in the elliptic group, even for different
input points and arbitrary common summands. -/
noncomputable section
namespace Elm.Shorter
open Orbit Affine Volume
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped nonZeroDivisors
variable {K : Type} [Field K] [Cubic K]

def mass (l : List (Dot K)) := (l.map (fun p => J p.flip)).prod
def source (l : List (Dot K)) (W : Rep K) := l.foldr (fun p M => (A p).both M) W

theorem source_cl (l : List (Dot K)) (W : Rep K) : cl (source l W) = many l + cl W := by
  induction l with
  | nil => simp [source,many]
  | cons p l h =>
    change cl ((A p).both (source l W)) = _
    rw [cl_both,h,←add_assoc]; rfl

theorem over (l : List (Dot K)) (hl : ∀ p ∈ l, p.y ≠ 0)
    {W : Rep K} {n : ℕ} {I : Ideal (R K)} (h : Carries (Sections W) n I) :
    Carries (Sections (source l W)) (n+2*l.length) (mass l * I) := by
  induction l with
  | nil => simpa [mass,source]
  | cons p l ih =>
    have ht := twisted (hl p List.mem_cons_self) (ih (fun q hq => hl q (List.mem_cons_of_mem p hq))) 1
    rw [pow_one,←mul_assoc,show n+2*l.length+2*1 = n+2*(p::l).length by simp; omega] at ht
    exact ht

theorem invertible (l : List (Dot K)) : ∃ (J' : Ideal (R K)) (a : R K),
    a ≠ 0 ∧ mass l * J' = Ideal.span {a} := by
  induction l with
  | nil => exact ⟨1,1,one_ne_zero,by simp [mass]⟩
  | cons p l ih =>
    obtain ⟨L,a,ha,h⟩ := ih
    refine ⟨J p * L,horiz p.x * a,mul_ne_zero (hne _) ha,?_⟩
    change J p.flip * mass l * _ = _
    rw [mul_mul_mul_comm,at_pair,h,Ideal.span_singleton_mul_span_singleton]

theorem mass_ne (l : List (Dot K)) : mass l ≠ ⊥ := by
  obtain ⟨L,a,ha,h⟩ := invertible l
  intro e
  rw [e,show (⊥:Ideal (R K)) = 0 from rfl,zero_mul] at h
  exact ha (Ideal.span_singleton_eq_bot.mp h.symm)

variable [DecidableEq K]

theorem classes (l : List (Dot K)) :
    ∃ u : (FractionalIdeal (R K)⁰ (FractionRing (R K)))ˣ,
      (u : FractionalIdeal (R K)⁰ (FractionRing (R K))) = ↑(mass l) ∧
      Additive.ofMul (ClassGroup.mk u) = -Point.toClass (total l) := by
  induction l with
  | nil =>
    refine ⟨1,by simp [mass],?_⟩
    rw [map_one,show total (K:=K) [] = 0 from rfl,map_zero,neg_zero]
    rfl
  | cons p l ih =>
    obtain ⟨u,hu,h⟩ := ih
    refine ⟨XYIdeal' (ok p.flip.h) * u,?_,?_⟩
    · rw [Units.val_mul,hu,show mass (p::l) = J p.flip * mass l from rfl,
        FractionalIdeal.coeIdeal_mul]
      rfl
    · rw [map_mul,ofMul_mul]
      change Point.toClass p.flip.pt + _ = -Point.toClass (p.pt + total l)
      rw [neg_pt,map_neg,h,map_add,neg_add]

theorem cancel_list {a b : R K} {I : Ideal (R K)} {l : List (Dot K)} (hi : I ≠ ⊥)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : Ideal.span {a} * I = Ideal.span {b} * (mass l * I)) :
    total l = 0 := by
  obtain ⟨L,c,hc,he⟩ := invertible l
  rw [←mul_assoc] at h
  have hh : Ideal.span {a} = Ideal.span {b} * mass l :=
    le_antisymm (trim_left (L:=L) (mul_ne_zero hb hc) hi
      (by rw [mul_assoc,he,Ideal.span_singleton_mul_span_singleton]) h.le) (trim ha hi h.ge)
  obtain ⟨w,hw,hw'⟩ := Ideal.mem_span_singleton_mul.mp
    ((Ideal.span_singleton_le_iff_mem _).mp hh.le)
  rw [←hw',←Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_right_inj hb] at hh
  obtain ⟨u,hu,hu'⟩ := classes l
  have hu₀ := (ClassGroup.mk_eq_one_of_coe_ideal hu).mpr
      ⟨w,fun h => ha (hw'.symm.trans (by rw [h,mul_zero])),hh.symm⟩
  apply (Point.toClass_eq_zero _).mp
  rw [←neg_eq_zero,←hu',hu₀]
  rfl

end Elm.Shorter
