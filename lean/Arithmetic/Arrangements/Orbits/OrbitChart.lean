import Arithmetic.Arrangements.Orbits.OrbitSurface

/-!
A nonzero denominator vanishing at a rational point can be mapped to
a generator of its own annihilator arbitrarily close to that point.
-/
noncomputable section
namespace Orbit.Slice
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (φ : R →ₐ[K] K) (h : R)

structure Chart where
  S : Type
  [ring : CommRing S]
  [alg : Algebra K S]
  [fin : Module.Finite K S]
  point : R →ₐ[K] S
  jet : Jet S
  eq : point h = jet.h
  m : Ideal S
  n : ℕ
  nil : m^n = ⊥
  res : ∀ x, φ x = 0 → point x ∈ m

attribute [instance] Chart.ring Chart.alg Chart.fin
variable [IsDomain R] [IsNoetherianRing R] [Algebra.FiniteType K R]

theorem from_minimal (hn : h ≠ 0)
    (hm : RingHom.ker φ ∈ (Ideal.span {h}).minimalPrimes) : Nonempty (Chart φ h) := by
  haveI := at_point φ
  obtain ⟨n,J,hj,_,D,hD⟩ := finite_jet hn hm
  haveI := finite φ hj
  let f := Ideal.Quotient.mkₐ K J
  refine ⟨⟨R ⧸ J,f,D,hD.symm,(RingHom.ker φ).map f,n,?_,
    fun x hx => Ideal.mem_map_of_mem f (RingHom.mem_ker.mpr hx)⟩⟩
  rw [←Ideal.map_pow,←le_bot_iff,Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hj hx))

theorem slice (hn : h ≠ 0) (hz : φ h = 0) : Nonempty (Chart φ h) := by
  haveI := at_point φ
  obtain ⟨p,hp,hpm,hout,hmax⟩ := maximal_avoid (RingHom.ker φ) h hn
  let f := Ideal.Quotient.mkₐ K p
  let ψ := Ideal.Quotient.liftₐ p φ (fun _ hx => hpm hx)
  have he (x) : ψ (f x) = φ x := rfl
  haveI := at_point ψ
  haveI := Algebra.FiniteType.of_surjective f (Ideal.Quotient.mkₐ_surjective K p)
  have hh : f h ≠ 0 := fun h0 => hout (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hm := minimal (RingHom.ker ψ) (f h) hh (show ψ (f h) = 0 from hz)
    (thin_quotient φ hmax ψ he)
  obtain ⟨C⟩ := from_minimal ψ _ hh hm
  exact ⟨⟨C.S,C.point.comp f,C.jet,C.eq,C.m,C.n,C.nil,fun x hx => C.res (f x) hx⟩⟩

end Orbit.Slice
