import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Point ideals and the second kernel in the cubic comparison

The reflection formula of Mathlib is used in the long Weierstrass model, over
any field. It persists in a commutative algebra even when the algebra has zero
divisors. The subsequent cancellation is made in the coordinate ring.
-/

noncomputable section
namespace PointIdeal

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {K A : Type*} [Field K] [CommRing A] {W : WeierstrassCurve.Affine K} {a b : K}

/-- D_p(x), in polynomial form so that it also makes sense at a. -/
def dividedDifference [Algebra K A] (W : WeierstrassCurve.Affine K) (a b : K) (x : A) : A :=
  x ^ 2 + algebraMap K A (a + W.a₂) * x +
    algebraMap K A (a ^ 2 + W.a₂ * a + W.a₄ - b * W.a₁)

/-- The factorization underlying the second relation on a_p and b_p
holds at every affine point, without a ramification hypothesis. -/
theorem dividedDifference_mul [Algebra K A] (hp : W.Equation a b) (x y : A)
    (he : y ^ 2 + (algebraMap K A W.a₁ * x + algebraMap K A W.a₃) * y =
      x ^ 3 + algebraMap K A W.a₂ * x ^ 2 + algebraMap K A W.a₄ * x + algebraMap K A W.a₆) :
    (y - algebraMap K A b) *
      (y + (algebraMap K A W.a₁ * x + algebraMap K A W.a₃) + algebraMap K A b) =
      (x - algebraMap K A a) * dividedDifference W a b x := by
  have h := congrArg (algebraMap K A) ((equation_iff a b).mp hp)
  simp only [dividedDifference, map_sub, map_add, map_mul, map_pow] at h ⊢
  linear_combination he - h

/-- At a smooth point fixed by reflection, D_p(a) is nonzero.
This includes characteristic two. -/
theorem dividedDifference_ne_zero (hp : W.Nonsingular a b) (hr : W.negY a b = b) :
    dividedDifference W a b a ≠ 0 := by
  have h := ((nonsingular_iff a b).mp hp).2.resolve_right (not_not.mpr hr.symm)
  intro hd
  apply h
  change a ^ 2 + (a + W.a₂) * a + (a ^ 2 + W.a₂ * a + W.a₄ - b * W.a₁) = 0 at hd
  linear_combination -hd

/-- In a commutative algebra containing a solution of the long equation, the
two reflected point ideals multiply to the ideal of the vertical line.
The hypothesis requires smoothness only at the marked field-valued point. -/
theorem reflected_mul [Algebra K A] (hp : W.Nonsingular a b) (x y : A)
    (he : y ^ 2 + (algebraMap K A W.a₁ * x + algebraMap K A W.a₃) * y =
      x ^ 3 + algebraMap K A W.a₂ * x ^ 2 + algebraMap K A W.a₄ * x + algebraMap K A W.a₆) :
    Ideal.span {x - algebraMap K A a, y - algebraMap K A b} *
      Ideal.span {x - algebraMap K A a, y - algebraMap K A (W.negY a b)} =
      Ideal.span {x - algebraMap K A a} := by
  have hroot : eval₂ (eval₂RingHom (algebraMap K A) x) y W.polynomial = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C, coe_eval₂RingHom]
    exact sub_eq_zero.mpr he
  have h := congrArg (Ideal.map (AdjoinRoot.lift _ _ hroot)) (XYIdeal_neg_mul hp)
  rw [mul_comm]
  simpa only [XYIdeal, XIdeal, XClass, YClass, mk, Ideal.map_mul, Ideal.map_span,
    Set.image_pair, Set.image_singleton, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom,
    eval₂_sub, eval₂_X] using h

/-- If the two points coincide, membership in the third ideal power tests
divisibility by the vertical line. Cancellation needs only regularity of t. -/
theorem ramified_mem_iff {t s v : A} {J : Ideal A} (ht : IsLeftRegular t)
    (hJ : J = Ideal.span {t, s}) (h2 : J ^ 2 = Ideal.span {t}) (hv : v ∈ J) :
    s * v ∈ J ^ 3 ↔ t ∣ v := by
  have htJ : t ∈ J ^ 2 := by rw [h2]; exact Ideal.subset_span rfl
  have hsJ : s ∈ J := by rw [hJ]; exact Ideal.subset_span (by simp)
  constructor
  · intro h
    have hm : J * Ideal.span {v} ≤ J ^ 3 := by
      have he : J = Ideal.span {t} ⊔ Ideal.span {s} := hJ.trans (Ideal.span_insert _ _)
      nth_rw 1 [he]
      rw [Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton, sup_le_iff, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem]
      exact ⟨by rw [pow_succ J 2]; exact Ideal.mul_mem_mul htJ hv, h⟩
    have hmul : J ^ 2 * Ideal.span {v} ≤ J ^ 2 * J ^ 2 := by
      calc
        _ = J * (J * Ideal.span {v}) := by rw [pow_two, mul_assoc]
        _ ≤ J * J ^ 3 := Ideal.mul_mono_right hm
        _ = J ^ 2 * J ^ 2 := by rw [← pow_add, ← pow_succ']
    have htv := hmul (Ideal.mul_mem_mul htJ (Ideal.subset_span (s := {v}) rfl))
    rw [h2, Ideal.mem_span_singleton_mul] at htv
    obtain ⟨z, hz, he⟩ := htv
    exact Ideal.mem_span_singleton.mp ((show z = v from ht he) ▸ hz)
  · intro h
    rw [pow_succ' J 2, h2]
    exact Ideal.mul_mem_mul hsJ (Ideal.mem_span_singleton.mpr h)

/-- Distinct points on a vertical line impose two independent conditions. -/
theorem distinct_dvd (hp : W.Nonsingular a b) (hn : W.negY a b ≠ b)
    {v : W.CoordinateRing} (hv : v ∈ XYIdeal W a (C b))
    (hv' : v ∈ XYIdeal W a (C (W.negY a b))) : XClass W a ∣ v := by
  have hy (c : K) : YClass W (C c) ∈ XYIdeal W a (C c) :=
    Ideal.subset_span (by simp)
  have hm := Ideal.sub_mem _ (Ideal.mul_mem_mul (hy (W.negY a b)) hv)
    (Ideal.mul_mem_mul hv' (hy b))
  rw [XYIdeal_neg_mul hp, mul_comm v, ← sub_mul] at hm
  let f : K →+* W.CoordinateRing := (mk W).comp (C.comp C)
  have he : YClass W (C (W.negY a b)) - YClass W (C b) = f (b - W.negY a b) := by
    rw [YClass, YClass, ← map_sub, sub_sub_sub_cancel_left, ← map_sub, ← map_sub]
    rfl
  rw [he] at hm
  have h := (XIdeal W a).mul_mem_left (f (b - W.negY a b)⁻¹) hm
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hn.symm), map_one, one_mul] at h
  exact Ideal.mem_span_singleton.mp h

open scoped Classical in
/-- The multiplier in the second short exact sequence, including the
ramified case where the inverse point is the point itself. -/
def step (W : WeierstrassCurve.Affine K) (a b : K) : W.CoordinateRing :=
  if W.negY a b = b then YClass W (C b) else XClass W a

/-- The fraction s v/(x-a) in the second sequence is regular. -/
theorem second_quotient (hp : W.Nonsingular a b) {v : W.CoordinateRing}
    (hv : v ∈ XYIdeal W a (C b)) :
    ∃! u, step W a b * v = XClass W a * u := by
  classical
  have hs : step W a b ∈ XYIdeal W a (C (W.negY a b)) := by
    by_cases hn : W.negY a b = b
    · rw [step, if_pos hn, hn]
      exact Ideal.subset_span (by simp)
    · rw [step, if_neg hn]
      exact Ideal.subset_span (by simp)
  have hm := Ideal.mul_mem_mul hs hv
  rw [XYIdeal_neg_mul hp] at hm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨u, hu, fun _ h => mul_left_cancel₀ (XClass_ne_zero a) (h.symm.trans hu)⟩

/-- For finite p, the kernel equation after clearing x-a. This statement
concerns the coordinate ring, before imposing either weight cutoff. -/
theorem second_kernel (hp : W.Nonsingular a b) {v w : W.CoordinateRing}
    (hv : v ∈ XYIdeal W a (C b)) (hw : w ∈ XYIdeal W a (C (W.negY a b))) :
    step W a b * v = XClass W a * w ↔
      ∃ u, v = XClass W a * u ∧ w = step W a b * u := by
  classical
  have hr : IsLeftRegular (XClass W a) := fun _ _ h => mul_left_cancel₀ (XClass_ne_zero a) h
  constructor
  · intro he
    have hd : XClass W a ∣ v := by
      by_cases hn : W.negY a b = b
      · have h2 := XYIdeal_neg_mul hp
        rw [hn, ← pow_two] at h2
        rw [hn] at hw
        apply (ramified_mem_iff (J := XYIdeal W a (C b)) hr rfl h2 hv).mp
        rw [step, if_pos hn] at he
        rw [he, pow_succ _ 2, h2]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw
      · rw [step, if_neg hn] at he
        exact distinct_dvd hp hn hv ((hr he).symm ▸ hw)
    obtain ⟨u, hu⟩ := hd
    refine ⟨u, hu, mul_left_cancel₀ (XClass_ne_zero (W' := W) a) ?_⟩
    rw [← he, hu, mul_left_comm]
  · rintro ⟨u, rfl, rfl⟩
    exact mul_left_comm _ _ _

end PointIdeal
