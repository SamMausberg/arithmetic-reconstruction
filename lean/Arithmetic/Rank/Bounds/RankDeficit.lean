import Arithmetic.Rank.Profiles.NCPolyRank
import Arithmetic.Rank.Circuits.TransferRank

/-!
# Exact rank discrepancy over arbitrary fields

For two rectangular matrices P,Q, optimizing rank(P-XQY) over fresh
unrestricted matrices X and Y gives truncated subtraction of ranks.
-/
namespace Profile
open Module LinearMap RankGap.Transfer

noncomputable section
variable {K U V W Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

theorem projected_identity (K U V : Type*) [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ (A : V →ₗ[K] U) (B : U →ₗ[K] V),
      rk (LinearMap.id - A ∘ₗ B) ≤ finrank K U - finrank K V := by
  let P := Fin (finrank K V - finrank K U) → K
  let Q := Fin (finrank K U - finrank K V) → K
  have he : finrank K (U × P) = finrank K (V × Q) := by
    simp only [P, Q, finrank_prod, finrank_pi, Fintype.card_fin]
    omega
  let E := LinearEquiv.ofFinrankEq (U × P) (V × Q) he
  let C := E.toLinearMap ∘ₗ LinearMap.inl K U P
  let D := LinearMap.fst K U P ∘ₗ E.symm.toLinearMap
  let A := D ∘ₗ LinearMap.inl K V Q
  let B := LinearMap.fst K V Q ∘ₗ C
  refine ⟨A, B, ?_⟩
  have hid : D ∘ₗ C = LinearMap.id := by
    ext u
    simp [C, D]
  have hf : LinearMap.id - A ∘ₗ B =
      (D ∘ₗ LinearMap.inr K V Q) ∘ₗ (LinearMap.snd K V Q ∘ₗ C) := by
    rw [← hid]
    ext u
    change D (C u) - D ((C u).1,0) = D (0,(C u).2)
    rw [← map_sub]
    congr 1
    ext <;> simp
  rw [hf]
  exact (rk_comp_right _ _).trans ((rk_codomain _).trans (by
    simp [Q]))

omit [FiniteDimensional K U] [FiniteDimensional K W] in
theorem deficit_lower (P : U →ₗ[K] V) (Q : W →ₗ[K] Z) (A : Z →ₗ[K] V) (B : U →ₗ[K] W) :
    rk P - rk Q ≤ rk (P - A ∘ₗ Q ∘ₗ B) := by
  have h := rk_le P (A ∘ₗ Q ∘ₗ B)
  have h' : rk (A ∘ₗ Q ∘ₗ B) ≤ rk Q :=
    (rk_comp_right _ _).trans (rk_comp_left _ _)
  omega

theorem deficit_exact (P : U →ₗ[K] V) (Q : W →ₗ[K] Z) :
    ∃ (A : Z →ₗ[K] V) (B : U →ₗ[K] W), rk (P - A ∘ₗ Q ∘ₗ B) = rk P - rk Q := by
  obtain ⟨X, Y, h⟩ := projected_identity K (LinearMap.range P) (LinearMap.range Q)
  obtain ⟨X', hX⟩ := ((LinearMap.range P).subtype ∘ₗ X).exists_extend
  obtain ⟨Y', hY⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
  let B := Y' ∘ₗ Y ∘ₗ P.rangeRestrict
  refine ⟨X', B, le_antisymm ?_ (deficit_lower _ _ _ _)⟩
  have hf : P - X' ∘ₗ Q ∘ₗ B = (LinearMap.range P).subtype ∘ₗ
      ((LinearMap.id - X ∘ₗ Y) ∘ₗ P.rangeRestrict) := by
    have hf' : Q ∘ₗ Y' = (LinearMap.range Q).subtype := by
      have := congrArg (fun T ↦ (LinearMap.range Q).subtype ∘ₗ T) hY
      exact this
    unfold B
    change P - (X' ∘ₗ Q ∘ₗ Y') ∘ₗ (Y ∘ₗ P.rangeRestrict) = _
    rw [hf', hX]
    ext x
    simp
  rw [hf]
  exact (rk_comp_right _ _).trans ((rk_comp_left _ _).trans h)

section Matrices

variable {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]

omit [Fintype m] in
theorem rank_as_map [DecidableEq n] (P : Matrix m n K) : P.rank = rk (Matrix.toLin' P) :=
  rfl

theorem matrix_deficit_lower (P : Matrix m n K) (Q : Matrix r s K)
    (A : Matrix m r K) (B : Matrix s n K) :
    P.rank - Q.rank ≤ (P - A * Q * B).rank := by
  classical
  simp only [rank_as_map, map_sub, Matrix.toLin'_mul, LinearMap.comp_assoc]
  exact deficit_lower _ _ _ _

theorem matrix_deficit_exact (P : Matrix m n K) (Q : Matrix r s K) :
    ∃ (A : Matrix m r K) (B : Matrix s n K), (P - A * Q * B).rank = P.rank - Q.rank := by
  classical
  obtain ⟨A, B, h⟩ := deficit_exact (Matrix.toLin' P) (Matrix.toLin' Q)
  refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B, ?_⟩
  simp only [rank_as_map, map_sub, Matrix.toLin'_mul, LinearMap.comp_assoc, Matrix.toLin'_toMatrix']
  exact h

end Matrices
end
end Profile
