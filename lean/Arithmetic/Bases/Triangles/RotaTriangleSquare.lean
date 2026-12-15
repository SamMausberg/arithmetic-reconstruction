import Arithmetic.Bases.Triangles.RotaTrianglePositive

/-! # Latin squares and the signed reference table -/

noncomputable section
namespace Rota.Triangle

variable {G : Type*}

def pair (L : Set (Tri G)) (i : Fin 3) (x y : G) : Prop :=
  ∃ t ∈ L, t i = x ∧ t (i+1) = y

def Square (L : Set (Tri G)) : Prop :=
  ∀ i : Fin 3, ∀ x y, ∃! t, t ∈ L ∧ t i = x ∧ t (i+1) = y

variable [Group G]

def reference : Set (Tri G) := {t | Latin t}

structure Signed (χ : G → Bool) : Prop where
  third_sign : ∀ x y, χ (third x y) = xor (χ x) (χ y)
  invol : ∀ u q, χ u ≠ χ q → (q⁻¹ * u)*(q⁻¹ * u) = 1
  many : ∀ b, (Set.univ : Set G).ncard ≤ 2 * {q : G | χ q ≠ b}.ncard

end Rota.Triangle
