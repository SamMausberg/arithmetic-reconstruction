import Arithmetic.Rank.Fittings.GraphLower
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
A direct bridge between the factorizations and mathlib's Matrix.rank.
There is no symmetry requirement on a fitting matrix.
-/

namespace RankGap.Graph922

open RankGap Module

abbrev BlockMatrix (K : Type*) (N : ℕ) := Matrix (Node × Fin N) (Node × Fin N) K

variable {K : Type*} [Field K] {N : ℕ}

/-- An N-representation. The first component of each index is the vertex. -/
def Represents (M : BlockMatrix K N) : Prop :=
  (∀ i a b, M (i,a) (i,b) = if a = b then 1 else 0) ∧
  (∀ i j, Nonedge i j → ∀ a b, M (i,a) (j,b) = 0)

noncomputable section

def columns (M : BlockMatrix K N) : Submodule K (Node × Fin N → K) :=
  Submodule.span K (Set.range M.col)

def oneColumn (M : BlockMatrix K N) (j : Node) (b : Fin N) : columns M :=
  ⟨M.col (j,b), Submodule.subset_span ⟨(j,b), rfl⟩⟩

def Qmat (M : BlockMatrix K N) (j : Node) : (Fin N → K) →ₗ[K] columns M :=
  ∑ b, (LinearMap.proj b : (Fin N → K) →ₗ[K] K).smulRight (oneColumn M j b)

def Lmat (M : BlockMatrix K N) (i : Node) : columns M →ₗ[K] (Fin N → K) :=
  LinearMap.pi (fun a => LinearMap.proj (i,a) ∘ₗ (columns M).subtype)

theorem product_entry (M : BlockMatrix K N) (i j : Node) (v : Fin N → K) (a : Fin N) :
    Lmat M i (Qmat M j v) a = ∑ b, v b * M (i,a) (j,b) := by
  simp only [Qmat, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

def matrixFactor (M : BlockMatrix K N) (h : Represents M) (i : Node) :
    Vertex K (Fin N → K) (columns M) where
  Q := Qmat M i
  L := Lmat M i
  diag := by
    intro v
    funext a
    rw [product_entry]
    simp [h.1]

theorem matrix_lower (M : BlockMatrix K N) (hN : 0 < N) (h : Represents M) :
    8 * N + 1 ≤ M.rank := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have fit : Fitting (matrixFactor M h) := by
    apply (fitting_iff _).mpr
    intro i j hij v
    funext a
    change Lmat M i (Qmat M j v) a = 0
    simp [product_entry, h.2 i j hij]
  have bound := fit.lower
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa only [finrank_pi, Fintype.card_fin] using bound

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def readAll (v : Node → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V) :
    W →ₗ[K] (Node × Fin N → K) :=
  LinearMap.pi (fun i => LinearMap.proj i.2 ∘ₗ e.symm.toLinearMap ∘ₗ (v i.1).L)

def writeOne (v : Node → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V)
    (j : Node × Fin N) : W := (v j.1).Q (e (Pi.single j.2 1))

def factorMatrix (v : Node → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V) : BlockMatrix K N :=
  Matrix.of (fun i j => readAll v e (writeOne v e j) i)

theorem factor_represents (v : Node → Vertex K V W) (fit : Fitting v)
    (e : (Fin N → K) ≃ₗ[K] V) : Represents (factorMatrix v e) := by
  constructor
  · intro i a b
    change e.symm ((v i).L ((v i).Q (e (Pi.single b 1)))) a = _
    rw [Vertex.diag, LinearEquiv.symm_apply_apply, Pi.single_apply]
  · intro i j hij a b
    change e.symm ((v i).L ((v j).Q (e (Pi.single b 1)))) a = _
    rw [((fitting_iff v).mp fit i j hij), map_zero]
    rfl

theorem factor_rank_le [FiniteDimensional K W] (v : Node → Vertex K V W)
    (e : (Fin N → K) ≃ₗ[K] V) : (factorMatrix v e).rank ≤ finrank K W := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have sub : Submodule.span K (Set.range (factorMatrix v e).col) ≤
      LinearMap.range (readAll v e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨writeOne v e j, rfl⟩
  exact (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)

theorem upper_from_factors [FiniteDimensional K V] [FiniteDimensional K W]
    (v : Node → Vertex K V W) (fit : Fitting v) (dim : finrank K V = N) :
    ∃ M : BlockMatrix K N, Represents M ∧ M.rank ≤ finrank K W := by
  let e : (Fin N → K) ≃ₗ[K] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, dim])
  exact ⟨factorMatrix v e, factor_represents v fit e, factor_rank_le v e⟩

end
end RankGap.Graph922
