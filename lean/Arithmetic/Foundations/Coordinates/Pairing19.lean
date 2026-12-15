import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# A certificate against distributivity

For a triple of subgroups Y, take an additive relation on Y and a relation
among the annihilators. A cross evaluation vanishes on the sum of pairwise
relations. The certificate works for every abelian target of the characters.
-/

namespace Pairing19

variable {G C : Type*} [AddCommGroup G] [AddCommGroup C]

/-- A character on the first member of a dual relation kills the two
pairwise terms at the second member of the primal triple. -/
theorem kills_pairs (Y₁ Y₂ Y₃ : Submodule ℤ G) (f g h : G →+ C)
    (hf : ∀ x ∈ Y₁, f x = 0) (hg : ∀ x ∈ Y₂, g x = 0)
    (hh : ∀ x ∈ Y₃, h x = 0) (hs : ∀ x, f x + g x + h x = 0)
    {x : G} (hx : x ∈ (Y₂ ⊓ Y₁) ⊔ (Y₂ ⊓ Y₃)) : f x = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have q := hs b
  rw [hg b hb.1, hh b hb.2, add_zero, add_zero] at q
  rw [map_add, hf a ha.2, q, add_zero]

/-- The simultaneous obstruction. No freeness, field, or finiteness assumption
is needed for this direction. -/
theorem cross_zero (Y₁ Y₂ Y₃ : Submodule ℤ G) (f g h : G →+ C)
    (hf : ∀ x ∈ Y₁, f x = 0) (hg : ∀ x ∈ Y₂, g x = 0)
    (hh : ∀ x ∈ Y₃, h x = 0) (hs : ∀ x, f x + g x + h x = 0)
    (hd : Y₂ ⊓ (Y₁ ⊔ Y₃) = (Y₂ ⊓ Y₁) ⊔ (Y₂ ⊓ Y₃))
    {x y z : G} (hx : x ∈ Y₁) (hy : y ∈ Y₂) (hz : z ∈ Y₃)
    (hw : x + y + z = 0) : f y = 0 := by
  apply kills_pairs Y₁ Y₂ Y₃ f g h hf hg hh hs
  rw [← hd]
  refine ⟨hy, Submodule.mem_sup.mpr ⟨-x, Y₁.neg_mem hx, -z, Y₃.neg_mem hz, ?_⟩⟩
  calc
    -x + -z = y - (x + y + z) := by abel
    _ = y := by rw [hw, sub_zero]

/-- Given a primal and a dual relation with cross evaluation of order p^d,
the exponents needed to put them on opposite sides of a distributive triple
sum to at least d. The order condition is expressed without choosing a
model of the character group. -/
theorem budget_bound (Y₁ Y₂ Y₃ : Submodule ℤ G) (f g h : G →+ C)
    (x y z : G) (p d a b : ℕ)
    (hw : x + y + z = 0) (hs : ∀ w, f w + g w + h w = 0)
    (horder : ∀ t < d, (p ^ t) • f y ≠ 0)
    (hx : (p ^ a) • x ∈ Y₁) (hy : (p ^ a) • y ∈ Y₂) (hz : (p ^ a) • z ∈ Y₃)
    (hf : ∀ w ∈ Y₁, (p ^ b) • f w = 0) (hg : ∀ w ∈ Y₂, (p ^ b) • g w = 0)
    (hh : ∀ w ∈ Y₃, (p ^ b) • h w = 0)
    (hd : Y₂ ⊓ (Y₁ ⊔ Y₃) = (Y₂ ⊓ Y₁) ⊔ (Y₂ ⊓ Y₃)) : d ≤ a + b := by
  have hw' : (p ^ a) • x + (p ^ a) • y + (p ^ a) • z = 0 := by
    rw [← smul_add, ← smul_add, hw, smul_zero]
  have hs' : ∀ w, (p ^ b) • f w + (p ^ b) • g w + (p ^ b) • h w = 0 := by
    intro w
    rw [← smul_add, ← smul_add, hs, smul_zero]
  have q : (p ^ b) • f ((p ^ a) • y) = 0 :=
    cross_zero Y₁ Y₂ Y₃ ((p ^ b) • f) ((p ^ b) • g) ((p ^ b) • h)
      hf hg hh hs' hd hx hy hz hw'
  rw [map_nsmul, ← mul_smul, ← pow_add, Nat.add_comm] at q
  exact le_of_not_gt (fun lt => horder (a + b) lt q)

end Pairing19
