import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Identifying marked lines without killing the common vector

The module proof first takes a quotient by the tails of the nilpotent shifts.
After that step the marked vectors in the direct sum are simultaneous
eigenvectors, with the same eigenvalue for each generator. The functional
below is coefficient sum on their span, extended to the ambient space.
-/

namespace Gluing14

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

def differences (k : Type*) [Field k] [Module k V] (w : I → V) : Submodule k V :=
  Submodule.span k (Set.range (fun p : I × I => w p.1 - w p.2))

theorem stable (w : I → V) (T : V →ₗ[k] V) (r : k)
    (ht : ∀ i, T (w i) = r • w i) {v : V} (hv : v ∈ differences k w) :
    T v ∈ differences k w := by
  have sub : differences k w ≤ (differences k w).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change T (w i - w j) ∈ differences k w
    rw [map_sub, ht i, ht j, ← smul_sub]
    exact (differences k w).smul_mem r (Submodule.subset_span ⟨(i,j),rfl⟩)
  exact sub hv

theorem common (w : I → V) (i j : I) :
    (Submodule.Quotient.mk (w i) : V ⧸ differences k w) =
      Submodule.Quotient.mk (w j) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem survives (w : I → V) (L : V →ₗ[k] k) (unit : ∀ i, L (w i) = 1) (i : I) :
    (Submodule.Quotient.mk (w i) : V ⧸ differences k w) ≠ 0 := by
  have sub : differences k w ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change L (w a - w b) = 0
    simp [unit]
  intro eq
  have h : L (w i) = 0 := sub ((Submodule.Quotient.mk_eq_zero _).mp eq)
  exact one_ne_zero ((unit i).symm.trans h)

theorem intersection [Nonempty I] (w : I → V) (L : V →ₗ[k] k) (unit : ∀ i, L (w i) = 1)
    (K : I → Set (V ⧸ differences k w))
    (mem : ∀ i, Submodule.Quotient.mk (w i) ∈ K i) :
    ∃ x, x ≠ 0 ∧ ∀ i, x ∈ K i := by
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  refine ⟨_, survives w L unit a, fun i => ?_⟩
  rw [common (k := k) w a i]
  exact mem i

end Gluing14
