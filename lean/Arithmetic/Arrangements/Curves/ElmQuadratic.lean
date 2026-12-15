import Arithmetic.Arrangements.Curves.ElmNorm

/-! Testing the norm twice, before and after translation by one,
suffices to remove a denominator. -/
noncomputable section
namespace Elm
open Polynomial WeierstrassCurve.Affine.CoordinateRing
variable {K : Type} [Field K] [Cubic K]

theorem norm_comb (p q : K[X]) :
    Algebra.norm K[X] (comb p q) = p ^ 2 - q ^ 2 * (X ^ 3 + C (c₁ K) * X + C (c₀ K)) := by
  rw [comb,Y₀,norm_smul_basis]
  simp [E]

theorem special (d : K[X]) : comb d 0 = algebraMap K[X] (R K) d := by
  rw [comb,zero_smul,add_zero,Algebra.smul_def,mul_one]

theorem bar (p q : K[X]) : comb p q * comb p (-q) =
    comb (Algebra.norm K[X] (comb p q)) 0 := by
  rw [norm_comb,special,map_sub,map_pow,map_mul,map_pow,map_add,map_add,map_pow,map_mul]
  simp only [comb,Algebra.smul_def,mul_one,map_neg]
  change (_ + _ * Y₀ K) * (_ + -_ * Y₀ K) =
    _ - _ * (X₀ K ^ 3 + c (c₁ K) * X₀ K + c (c₀ K))
  rw [← curve]
  ring

theorem divisor {d p q : K[X]} (hd : d ≠ 0)
    (h₁ : d ^ 2 ∣ p ^ 2 - q ^ 2 * (X ^ 3 + C (c₁ K) * X + C (c₀ K)))
    (h₂ : d ^ 2 ∣ (p+d) ^ 2 - q ^ 2 * (X ^ 3 + C (c₁ K) * X + C (c₀ K))) : d ∣ p ∧ d ∣ q := by
  have he : d ^ 2 ∣ d * (p * 2) := by
    convert dvd_sub (dvd_sub h₂ h₁) (dvd_refl (d^2)) using 1
    ring
  rw [pow_two,mul_dvd_mul_iff_left hd] at he
  have hu : IsUnit (2:K[X]) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (not_two K)).map C
  have h₃ := hu.dvd_mul_right.mp he
  have h₄ : Squarefree ((X : K[X]) ^ 3 + C (c₁ K) * X + C (c₀ K)) := by
    apply Polynomial.Separable.squarefree
    let R := C (4*c₁ K^3+27*c₀ K^2)⁻¹
    let L := 2*C (c₁ K)*X-3*C (c₀ K)
    refine ⟨R * (-9*L),R * (4*C (c₁ K)^2+3*X*L),?_⟩
    have he : R * (4*C (c₁ K)^3+27*C (c₀ K)^2) = 1 := by
      simpa only [map_mul,map_add,map_pow,map_ofNat,map_one] using
        congrArg (C : K →+* K[X]) (inv_mul_cancel₀ (regular K))
    simp only [derivative_add, derivative_X_pow,derivative_mul,derivative_C,derivative_X,
      zero_mul,zero_add,mul_one,add_zero,map_ofNat,Nat.cast_ofNat,show 3-1=2 from rfl,L]
    linear_combination he
  refine ⟨h₃,remove_square hd h₄ ?_⟩
  simpa only [sub_sub_cancel] using dvd_sub (pow_dvd_pow_of_dvd h₃ 2) h₁

theorem reduce {d : K[X]} {w : R K} {J : Ideal (R K)} (hd : d ≠ 0) (hj : J ≠ ⊥)
    (h : ∀ z ∈ J, ∃ y ∈ J, w * z = comb d 0 * y) : comb d 0 ∣ w := by
  obtain ⟨p,q,rfl⟩ := split w
  have h₁ := norm_dvd hj h
  have h₂ : Algebra.norm K[X] (comb d 0) ∣ Algebra.norm K[X] (comb (p+d) q) := by
    apply norm_dvd hj
    intro z hz
    obtain ⟨y,hy,he⟩ := h z hz
    refine ⟨y+z,J.add_mem hy hz,?_⟩
    rw [show comb (p+d) q = comb p q + comb d 0 from by simpa using comb_add p q d 0,
      add_mul,he,mul_add]
  simp only [norm_comb,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at h₁ h₂
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := divisor hd h₁ h₂
  refine ⟨comb u v,?_⟩
  simp only [comb,Algebra.smul_def,map_zero,map_mul]
  ring

theorem closed_ratio {a x : R K} {J : Ideal (R K)} (ha : a ≠ 0) (hj : J ≠ ⊥)
    (h : ∀ z ∈ J, ∃ y ∈ J, x * z = a * y) : a ∣ x := by
  obtain ⟨p,q,rfl⟩ := split a
  let d := Algebra.norm K[X] (comb p q)
  have hd : d ≠ 0 := mt Algebra.norm_eq_zero_iff.mp ha
  have hb : comb p (-q) ≠ 0 := by
    intro h0
    have hn := congrArg (Algebra.norm K[X]) h0
    rw [norm_comb,neg_sq,←norm_comb,Algebra.norm_zero] at hn
    exact hd hn
  have hdvd : comb d 0 ∣ x * comb p (-q) := by
    apply reduce hd hj
    intro z hz
    obtain ⟨y,hy,he⟩ := h z hz
    refine ⟨y,hy,?_⟩
    rw [show comb d 0 = comb p q * comb p (-q) from (bar ..).symm]
    linear_combination comb p (-q) * he
  rw [show comb d 0 = comb p q * comb p (-q) from (bar ..).symm] at hdvd
  exact (mul_dvd_mul_iff_right hb).mp hdvd

end Elm
