import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Clearing a denominator on a nonzero ideal

The determinant argument in Lemma 115.6 applies to any integrally closed
domain and any nonzero, finitely generated ideal. For the application the
ring is the coordinate ring of a smooth affine curve.
-/

namespace PointIdeal

open IsFractionRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

theorem denominator {I : Ideal R} (hi : I ≠ ⊥) (hfg : I.FG) {a w : R} (ha : a ≠ 0)
    (h : ∀ x ∈ I, ∃ y ∈ I, w * x = a * y) : a ∣ w := by
  let K := FractionRing R
  let f := Algebra.linearMap R K
  let J := Submodule.map f I
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hne : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ inj).mpr ha
  have hj : J ≠ ⊥ := by
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    have hxj : f x ∈ J := ⟨x,hx,rfl⟩
    intro e
    rw [e,Submodule.mem_bot] at hxj
    exact hx0 (inj (hxj.trans (map_zero (algebraMap R K)).symm))
  have integral : IsIntegral R (algebraMap R K w / algebraMap R K a) := by
    apply isIntegral_of_smul_mem_submodule J hj (Submodule.FG.map f hfg)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h x hx
    refine ⟨y,hy,?_⟩
    change algebraMap R K y = algebraMap R K w / algebraMap R K a * algebraMap R K x
    rw [div_mul_eq_mul_div,eq_div_iff hne,mul_comm,←map_mul,←map_mul,he]
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff K).mp inferInstance integral
  refine ⟨b,inj ?_⟩
  rw [map_mul,mul_comm, (eq_div_iff hne).mp hb]

end PointIdeal
