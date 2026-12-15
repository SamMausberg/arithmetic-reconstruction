import Arithmetic.Arrangements.Orbits.OrbitArtin
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Finite-dimensionality of the thickening and the descent of the marked point. -/
noncomputable section
namespace Orbit.Slice
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (φ : R →ₐ[K] K)

theorem at_point : (RingHom.ker φ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φ (fun x => ⟨algebraMap K R x,φ.commutes x⟩)

theorem finite [Algebra.FiniteType K R] {n : ℕ} {J : Ideal R}
    (hs : RingHom.ker φ ^ n ≤ J) : Module.Finite K (R ⧸ J) := by
  rw [Algebra.finite_iff_isIntegral_and_finiteType]
  let f := Ideal.Quotient.mkₐ K J
  have hf := Ideal.Quotient.mkₐ_surjective K J
  refine ⟨⟨?_⟩,Algebra.FiniteType.of_surjective f hf⟩
  intro y
  obtain ⟨x,rfl⟩ := hf y
  have hu : x - algebraMap K R (φ x) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,φ.commutes]
    exact sub_self _
  have hn : (f x - algebraMap K (R ⧸ J) (φ x)) ^ (n+1) = 0 := by
    rw [← f.commutes,←map_sub,←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hs (Ideal.pow_le_pow_right (Nat.le_succ _) (Ideal.pow_mem_pow hu _)))
  have hi : IsIntegral K (f x - algebraMap K (R ⧸ J) (φ x)) :=
    IsIntegral.of_pow (Nat.succ_pos n) (by rw [hn]; exact isIntegral_zero)
  simpa only [sub_add_cancel] using hi.add (isIntegral_algebraMap (x := φ x))

theorem thin_quotient {h : R} {p : Ideal R} (hmax : ∀ q : Ideal R, q.IsPrime →
    q ≤ RingHom.ker φ → p < q → h ∈ q)
    (ψ : (R ⧸ p) →ₐ[K] K) (he : ∀ x, ψ (Ideal.Quotient.mk p x) = φ x)
    (q : Ideal (R ⧸ p)) (hq : q.IsPrime) (hl : q ≤ RingHom.ker ψ) (hne : q ≠ ⊥) :
    Ideal.Quotient.mk p h ∈ q := by
  let f := Ideal.Quotient.mk p
  have hp : p ≤ Ideal.comap f q :=
    fun x hx => show f x ∈ q from (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ q.zero_mem
  have hs : p < Ideal.comap f q := by
    refine lt_of_le_of_ne hp ?_
    intro ha
    apply hne
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (ha.symm ▸
      (show x ∈ Ideal.comap f q from hy)))
  have hc : Ideal.comap f q ≤ RingHom.ker φ := by
    intro x hx
    rw [RingHom.mem_ker, ← he x]
    exact hl hx
  exact hmax _ (Ideal.comap_isPrime f q) hc hs

end Orbit.Slice
