import Arithmetic.Arrangements.Curves.ElmVolume

/-! A change of coordinates multiplies the maximal-minor ideal by a
scalar in the fraction field. We keep both scalars in the domain. -/
noncomputable section
namespace Elm.Volume
open Module Matrix
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} {I J : Ideal R}

theorem Carries.iso (h : Carries M n I) (e : M ≃ₗ[R] N) : Carries N n I := by
  obtain ⟨b,⟨d,hd,hb⟩,rfl⟩ := h
  let c (i : Fin n) := (b i).comp e.symm.toLinearMap
  refine ⟨c,⟨d,hd,fun f => ?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := hb (f.comp e.toLinearMap)
    exact ⟨a,fun z => by simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,c] using ha (e.symm z)⟩
  · apply congrArg (Ideal.span (α:=R))
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm ∘ x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨e ∘ x,?_⟩
      apply congrArg Matrix.det
      ext i j
      simp only [grid,Matrix.of_apply,c,LinearMap.comp_apply,LinearEquiv.coe_coe,
        Function.comp_apply,LinearEquiv.symm_apply_apply]

open scoped Pointwise in
theorem stretch (b : Fin n → M →ₗ[R] R) (x : R) :
    Ideal.span {x} * content b = Ideal.span (Set.range (fun y => x * (grid b y).det)) := by
  rw [content,Ideal.span_mul_span',Set.singleton_mul]
  rw [← Set.range_comp]
  rfl

variable [IsDomain R]
theorem scale (h : Carries M n I) (g : Carries M n J) (hj : J ≠ ⊥) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  obtain ⟨u,⟨d,hd,hu⟩,rfl⟩ := h
  obtain ⟨v,_,rfl⟩ := g
  choose p hp using (fun i => hu (v i))
  let P : Matrix (Fin n) (Fin n) R := Matrix.of p
  have he (z : Fin n → M) : P * grid u z = d • grid v z := by
    ext i j
    exact (hp i (z j)).symm
  have hdet (z : Fin n → M) : P.det * (grid u z).det = d ^ n * (grid v z).det := by
    rw [← det_mul,he,det_smul,Fintype.card_fin]
  have eq : Ideal.span {P.det} * content u = Ideal.span {d ^ n} * content v := by
    rw [stretch,stretch]
    exact congrArg Ideal.span (congrArg Set.range (funext hdet))
  refine ⟨P.det,d ^ n,?_,pow_ne_zero n hd,eq⟩
  intro hz
  have hl : Ideal.span {d ^ n} * content v ≠ ⊥ :=
    mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hd)) hj
  apply hl
  rw [← eq,hz,Ideal.span_singleton_eq_bot.mpr rfl]
  exact zero_mul _

end Elm.Volume
