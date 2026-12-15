import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
The arrow obstruction in "Finite determination of diagrams of finite flat
group schemes", §2.7. Work in a coefficient ring killed by 8 with injective
Frobenius lift. Only degrees zero through seven of the intertwining equation
are needed. This file proves that the two integral comparisons required by
the extensions and the extra arrow are incompatible. The construction and
sufficiency of the two reduction ideals are proved in the paper.
-/

namespace Arrow21

variable {R : Type*} [CommRing R]

/-- Coefficients through degree seven of
  (2 - 2u + u²) x - σ(x) = c·v, with σ(u)=u². -/
def Compatible (σ : R →+* R) (x v : ℕ → R) (c : R) : Prop :=
  (2 * x 0 - σ (x 0) = c * v 0) ∧
  (2 * x 1 - 2 * x 0 = c * v 1) ∧
  (2 * x 2 - 2 * x 1 + x 0 - σ (x 1) = c * v 2) ∧
  (2 * x 3 - 2 * x 2 + x 1 = c * v 3) ∧
  (2 * x 4 - 2 * x 3 + x 2 - σ (x 2) = c * v 4) ∧
  (2 * x 5 - 2 * x 4 + x 3 = c * v 5) ∧
  (2 * x 6 - 2 * x 5 + x 4 - σ (x 3) = c * v 6) ∧
  (2 * x 7 - 2 * x 6 + x 5 = c * v 7)

def cube (j : ℕ) : R := if j = 3 then 1 else 0

theorem cube_forces (eight : (8 : R) = 0) {σ : R →+* R} (hinj : Function.Injective σ)
    {x : ℕ → R} {c : R} (h : Compatible σ x cube c) : c = 0 ∧ 4 * x 2 = 0 := by
  have htwo : σ 2 = 2 := by
    rw [show (2:R) = 1 + 1 by ring, map_add, map_one]
  have hfour : σ 4 = 4 := by
    rw [show (4:R) = 2 + 2 by ring, map_add, htwo]
  unfold Compatible at h
  simp [cube] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have z0 : x 0 = 0 := by
    have hs : σ (x 0) = 2 * x 0 := by linear_combination -h0
    apply hinj
    apply hinj
    apply hinj
    simp [hs, htwo]
    linear_combination x 0 * eight
  have z1 : 2 * x 1 = 0 := by linear_combination h1 + 2 * z0
  have z2 : 2 * x 2 = σ (x 1) := by linear_combination h2 + z1 - z0
  have z3 : 4 * x 3 = 0 := by linear_combination 4 * h5 + (x 4 - x 5) * eight
  have z5 : 4 * x 5 = 0 := by linear_combination 4 * h7 + (x 6 - x 7) * eight
  have z4 : 4 * x 4 = 0 := by
    have hs := congrArg σ z3
    simp [hfour] at hs
    linear_combination 4 * h6 + hs + (x 5 - x 6) * eight
  have z3' : 2 * x 3 = 0 := by linear_combination 2 * h5 + z4 - z5
  have fixed : x 1 = 2 * x 2 := by
    apply hinj
    simp [htwo]
    linear_combination 2 * h4 - z2 - z4 + z3
  constructor
  · linear_combination z3' + fixed - h3
  · linear_combination z1 - 2 * fixed

theorem extra_arrow_impossible (eight : (8 : R) = 0) {σ : R →+* R}
    (hinj : Function.Injective σ) {x y v : ℕ → R} {a d : R} (unit : 4 * a ≠ 0)
    (ext₁ : Compatible σ x cube (d-a)) (ext₂ : Compatible σ y v (d-a))
    (arrow : 4 * y 2 + d * (1 + 4) = a) : False := by
  have hd : d = a := sub_eq_zero.mp (cube_forces eight hinj ext₁).1
  subst d
  have h : Compatible σ y cube 0 := by
    simpa [Compatible] using ext₂
  have hy := (cube_forces eight hinj h).2
  apply unit
  linear_combination arrow - hy

end Arrow21
