import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# Nearest split space (IA §2)

A split space is a product of subspaces in the given blocks. Enlarge
a candidate intersection to the product of its projections, or cut a
product back down by V. The two losses are dimensions of actual quotients.
-/
namespace Splitting24
open Module

variable {K ι : Type*} [Field K]
variable {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]


def product (U : ((i : ι) → Submodule K (H i))) : Submodule K ((i : ι) → H i) := Submodule.pi Set.univ U

def projections (X : Submodule K ((i : ι) → H i)) : ((i : ι) → Submodule K (H i)) := fun i => X.map (LinearMap.proj i)

theorem projects_iff (X : Submodule K ((i : ι) → H i)) (U : ((i : ι) → Submodule K (H i))) :
    projections X ≤ U ↔ X ≤ product U := by
  constructor
  · intro h x hx i _
    exact h i ⟨x, hx, rfl⟩
  · rintro h i _ ⟨x, hx, rfl⟩
    exact h hx i (Set.mem_univ _)

private def asPi (U : ((i : ι) → Submodule K (H i))) : product U ≃ₗ[K] (∀ i, U i) where
  toFun x i := ⟨x.val i, x.property i (Set.mem_univ _)⟩
  invFun x := ⟨fun i => x i, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] [∀ i, FiniteDimensional K (H i)]

theorem product_rank (U : ((i : ι) → Submodule K (H i))) :
    finrank K (product U) = ∑ i, finrank K (U i) := by
  rw [(asPi U).finrank_eq, Module.finrank_pi_fintype]

noncomputable def distance (V U : Submodule K ((i : ι) → H i)) : ℤ :=
  (finrank K V : ℤ) + finrank K U - 2 * finrank K (V ⊓ U : Submodule K ((i : ι) → H i))

noncomputable def score (X : Submodule K ((i : ι) → H i)) : ℤ :=
  2 * (finrank K X : ℤ) - ∑ i, (finrank K (projections X i) : ℤ)

variable (V X : Submodule K ((i : ι) → H i)) (U : ((i : ι) → Submodule K (H i)))

omit [Fintype ι] [∀ i, FiniteDimensional K (H i)] in
theorem trim : product (projections (V ⊓ product U)) ≤ product U := by
  have h := (projects_iff (V ⊓ product U) U).mpr inf_le_right
  exact fun _ hx i hi => h i (hx i hi)

omit [Fintype ι] [∀ i, FiniteDimensional K (H i)] in
theorem enlarge (h : X ≤ V) : X ≤ V ⊓ product (projections X) :=
  le_inf h ((projects_iff _ _).mp le_rfl)

theorem score_eq (X : Submodule K ((i : ι) → H i)) :
    score X = 2 * (finrank K X : ℤ) - finrank K (product (projections X)) := by
  simp [score, product_rank]

/-- The two optimizations agree at every threshold. -/
theorem threshold (t : ℤ) :
    (∃ U : ((i : ι) → Submodule K (H i)), distance V (product U) ≤ finrank K V - t) ↔
      ∃ X : Submodule K ((i : ι) → H i), X ≤ V ∧ t ≤ score X := by
  constructor
  · rintro ⟨U, eq⟩
    refine ⟨V ⊓ product U, inf_le_left, ?_⟩
    have := Submodule.finrank_mono (trim V U)
    rw [score_eq]
    unfold distance at eq
    omega
  · rintro ⟨X,h,eq⟩
    refine ⟨projections X, ?_⟩
    have := Submodule.finrank_mono (enlarge V X h)
    rw [score_eq] at eq
    unfold distance
    omega

/-- At an optimum there is no unused part of any block. -/
theorem nearest (best : ∀ W, distance V (product U) ≤ distance V (product W)) :
    product (projections (V ⊓ product U)) = product U := by
  have e : V ⊓ product (projections (V ⊓ product U)) = V ⊓ product U :=
    le_antisymm (inf_le_inf_left _ (trim V U)) (enlarge _ _ inf_le_left)
  specialize best (projections (V ⊓ product U))
  unfold distance at best
  rw [e] at best
  exact Submodule.eq_of_le_of_finrank_le (trim V U) (by omega)

/-- Conversely a maximizing intersection is already saturated. -/
theorem maximizing (h : X ≤ V) (best : ∀ Y ≤ V, score Y ≤ score X) :
    V ⊓ product (projections X) = X := by
  have e := trim V (projections X)
  have := Submodule.finrank_mono e
  specialize best (V ⊓ product (projections X)) inf_le_left
  rw [score_eq, score_eq] at best
  exact (Submodule.eq_of_le_of_finrank_le (enlarge V X h) (by omega)).symm

/-- Optimality of a compatible pair in one problem is equivalent to
optimality in the other. -/
theorem optimal_iff (hx : V ⊓ product U = X) (hu : product (projections X) = product U) :
    (∀ W, distance V (product U) ≤ distance V (product W)) ↔
    (∀ Y ≤ V, score Y ≤ score X) := by
  constructor
  · intro best Y h
    specialize best (projections Y)
    have := Submodule.finrank_mono (enlarge V Y h)
    unfold distance at best
    rw [hx] at best
    rw [score_eq, score_eq, hu]
    omega
  · intro best W
    specialize best (V ⊓ product W) inf_le_left
    have := Submodule.finrank_mono (trim V W)
    rw [score_eq, score_eq, hu] at best
    unfold distance
    rw [hx]
    omega

end Splitting24
