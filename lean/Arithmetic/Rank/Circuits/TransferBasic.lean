import Arithmetic.Rank.Fittings.Graph922

/-!
Factor fittings for arbitrary finite simple graphs. The normalized and
unnormalized rank sets are the general definitions in Graph922.lean.
-/

namespace RankGap.Transfer

open Module Graph922

abbrev Blocks (α K : Type*) (n : ℕ) := Matrix (α × Fin n) (α × Fin n) K

variable {α K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Matches (P : SimpleGraph α) (q : α → Vertex K V W) : Prop :=
  ∀ i j, i ≠ j → ¬P.Adj i j → (q i).forbids (q j)

noncomputable section

variable {N : ℕ} {P : SimpleGraph α}

def columns (M : Blocks α K N) : Submodule K (α × Fin N → K) :=
  Submodule.span K (Set.range M.col)

def oneColumn (M : Blocks α K N) (j : α) (b : Fin N) : columns M :=
  ⟨M.col (j,b), Submodule.subset_span ⟨(j,b), rfl⟩⟩

def Qmat (M : Blocks α K N) (j : α) : (Fin N → K) →ₗ[K] columns M :=
  ∑ b, (LinearMap.proj b : (Fin N → K) →ₗ[K] K).smulRight (oneColumn M j b)

def Lmat (M : Blocks α K N) (i : α) : columns M →ₗ[K] (Fin N → K) :=
  LinearMap.pi (fun a => LinearMap.proj (i,a) ∘ₗ (columns M).subtype)

theorem product_entry (M : Blocks α K N) (i j : α) (v : Fin N → K) (a : Fin N) :
    Lmat M i (Qmat M j v) a = ∑ b, v b * M (i,a) (j,b) := by
  simp only [Qmat, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

def factor (M : Blocks α K N) (h : FitsGraph P M) (i : α) :
    Vertex K (Fin N → K) (columns M) where
  Q := Qmat M i
  L := Lmat M i
  diag := by
    intro v
    funext a
    rw [product_entry]
    simp [h.1]

theorem factor_matches (M : Blocks α K N) (h : FitsGraph P M) :
    Matches P (factor M h) := by
  intro i j ne hij v
  funext a
  change Lmat M i (Qmat M j v) a = 0
  simp [product_entry, h.2 i j ne hij]

theorem factor_size [Fintype α] (M : Blocks α K N) :
    finrank K (columns M) = M.rank := (Matrix.rank_eq_finrank_span_cols M).symm

def readAll (v : α → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V) :
    W →ₗ[K] (α × Fin N → K) :=
  LinearMap.pi (fun i => LinearMap.proj i.2 ∘ₗ e.symm.toLinearMap ∘ₗ (v i.1).L)

def writeOne (v : α → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V)
    (j : α × Fin N) : W := (v j.1).Q (e (Pi.single j.2 1))

def matrix (v : α → Vertex K V W) (e : (Fin N → K) ≃ₗ[K] V) : Blocks α K N :=
  Matrix.of (fun i j => readAll v e (writeOne v e j) i)

theorem matrix_fits (v : α → Vertex K V W) (fit : Matches P v)
    (e : (Fin N → K) ≃ₗ[K] V) : FitsGraph P (matrix v e) := by
  constructor
  · intro i a b
    change e.symm ((v i).L ((v i).Q (e (Pi.single b 1)))) a = _
    rw [Vertex.diag, LinearEquiv.symm_apply_apply, Pi.single_apply]
  · intro i j ne hij a b
    change e.symm ((v i).L ((v j).Q (e (Pi.single b 1)))) a = _
    rw [fit i j ne hij, map_zero]
    rfl

theorem matrix_rank_le [Fintype α] [FiniteDimensional K W] (v : α → Vertex K V W)
    (e : (Fin N → K) ≃ₗ[K] V) : (matrix v e).rank ≤ finrank K W := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have sub : Submodule.span K (Set.range (matrix v e).col) ≤
      LinearMap.range (readAll v e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨writeOne v e j, rfl⟩
  exact (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)

theorem upper_from_factors [Fintype α] [FiniteDimensional K V] [FiniteDimensional K W]
    (v : α → Vertex K V W) (fit : Matches P v) (dim : finrank K V = N) :
    ∃ M : Blocks α K N, FitsGraph P M ∧ M.rank ≤ finrank K W := by
  let e : (Fin N → K) ≃ₗ[K] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, dim])
  exact ⟨matrix v e, matrix_fits v fit e, matrix_rank_le v e⟩

end
end RankGap.Transfer
