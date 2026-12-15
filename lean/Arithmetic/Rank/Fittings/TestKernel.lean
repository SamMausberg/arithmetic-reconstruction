import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recovering the product on a simultaneous kernel

Vanishing of the three link errors and of the spare component forces
the first coordinate to embed this simultaneous kernel in ker (c - ba).
The dimension lost is at most the sum of the four individual ranks.
-/
namespace RankGap.Selector
open Module LinearMap Submodule

variable {K V D : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup D] [Module K D]

theorem intersect_cost (U : Submodule K V) (f : V →ₗ[K] D) :
    finrank K U ≤ finrank K (U ⊓ ker f : Submodule K V) + finrank K (range f) := by
  have h := finrank_sup_add_finrank_inf_eq U (ker f)
  have h' := Submodule.finrank_le (U ⊔ ker f)
  have h'' := finrank_range_add_finrank_ker f
  omega

theorem product_bound (a b c X Y Z : V →ₗ[K] V) (U : V →ₗ[K] D)
    (inj : ∀ x, X x = 0 → Y x = 0 → Z x = 0 → U x = 0 → x = 0) :
    finrank K (range (c - b ∘ₗ a)) ≤
      finrank K (range (Y - a ∘ₗ X)) + finrank K (range (Z - b ∘ₗ Y)) +
      finrank K (range (Z - c ∘ₗ X)) + finrank K (range U) := by
  let A := Y - a ∘ₗ X
  let B := Z - b ∘ₗ Y
  let C := Z - c ∘ₗ X
  let E := ker A ⊓ ker B ⊓ ker C ⊓ ker U
  have coords (x : E) : Y x = a (X x) ∧ Z x = b (Y x) ∧ Z x = c (X x) ∧ U x = 0 :=
    ⟨sub_eq_zero.mp x.property.1.1.1, sub_eq_zero.mp x.property.1.1.2,
      sub_eq_zero.mp x.property.1.2, x.property.2⟩
  have hi : Function.Injective (X.domRestrict E) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    have e : X x = 0 := hx
    obtain ⟨hy,hz,_,hu⟩ := coords x
    exact Subtype.ext (inj x e (by rw [hy,e,map_zero]) (by rw [hz,hy,e,map_zero,map_zero]) hu)
  have hle : range (X.domRestrict E) ≤ ker (c - b ∘ₗ a) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨hy,hz,hc,_⟩ := coords x
    change c (X x) - b (a (X x)) = 0
    rw [← hc, hz, hy, sub_self]
  have hn := Submodule.finrank_mono hle
  rw [finrank_range_of_inj hi] at hn
  have h₁ := finrank_range_add_finrank_ker A
  have h₂ := intersect_cost (ker A) B
  have h₃ := intersect_cost (ker A ⊓ ker B) C
  have h₄ := intersect_cost (ker A ⊓ ker B ⊓ ker C) U
  have h₅ := finrank_range_add_finrank_ker (c - b ∘ₗ a)
  change finrank K (range (c - b ∘ₗ a)) ≤ finrank K (range A) + finrank K (range B) +
    finrank K (range C) + finrank K (range U)
  unfold E at hn
  omega

end RankGap.Selector

