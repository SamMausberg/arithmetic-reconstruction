import Arithmetic.Arrangements.Curves.ElmPole
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.EuclideanDomain

/-! An elementary cancellation test for quadratic affine curves. The
principal-ideal calculation takes place downstairs in the polynomial ring. -/
noncomputable section
namespace Elm
open Polynomial Module Submodule.IsPrincipal
variable {K : Type} [Field K] [Cubic K]

omit [Cubic K] in
theorem remove_square {d q D : K[X]} (hd : d ≠ 0) (hD : Squarefree D)
    (h : d ^ 2 ∣ q ^ 2 * D) : d ∣ q := by
  classical
  letI := EuclideanDomain.gcdMonoid K[X]
  let g := GCDMonoid.gcd d q
  have hg : g ≠ 0 := gcd_ne_zero_of_left hd
  have ht : IsCoprime (d/g) (q/g) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  have ha : g * (d/g) = d := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hb : g * (q/g) = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have he : (d/g)^2 ∣ (q/g)^2 * D := by
    rw [←mul_dvd_mul_iff_left (pow_ne_zero 2 hg),←mul_assoc,←mul_pow,←mul_pow,ha,hb]
    exact h
  have hu : IsUnit (d/g) := hD _ (by rw [←pow_two]; exact ht.pow.dvd_of_dvd_mul_left he)
  simpa only [ha,hb] using mul_dvd_mul_left g (show d/g ∣ q/g from hu.dvd)

theorem norm_dvd {a x : R K} {J : Ideal (R K)} (hj : J ≠ ⊥)
    (h : ∀ z ∈ J, ∃ y ∈ J, x * z = a * y) :
    Algebra.norm K[X] a ∣ Algebra.norm K[X] x := by
  let N := Algebra.norm K[X] (S:=R K)
  let G := Set.range (fun z : J => N z.val)
  let B := Ideal.span G
  obtain ⟨b,he⟩ := Submodule.IsPrincipal.principal B
  have hb : b ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    have hm : N z ∈ B := Ideal.subset_span (show N z ∈ G from ⟨⟨z,hz⟩,rfl⟩)
    intro h0
    rw [he,h0,Submodule.span_zero_singleton,Submodule.mem_bot] at hm
    exact hn (Algebra.norm_eq_zero_iff.mp hm)
  have hle : Ideal.span {N x} * B ≤ Ideal.span {N a} * B := by
    rw [show B = Ideal.span G from rfl,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨s,hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨hs,hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨t,hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨ht,hr⟩ := Set.mem_iUnion.mp hr
    obtain rfl := Set.mem_singleton_iff.mp hs
    obtain ⟨z,rfl⟩ := ht
    obtain rfl := Set.mem_singleton_iff.mp hr
    obtain ⟨y,hy,hyz⟩ := h _ z.property
    change N x * N z.val ∈ Ideal.span {N a} * B
    rw [←map_mul,hyz,map_mul]
    exact Ideal.mem_span_singleton_mul.mpr ⟨N y,
      Ideal.subset_span (show N y ∈ G from ⟨⟨y,hy⟩,rfl⟩),rfl⟩
  rw [show B = Ideal.span {b} from he,Ideal.span_singleton_mul_left_mono hb] at hle
  exact Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp hle)

end Elm
