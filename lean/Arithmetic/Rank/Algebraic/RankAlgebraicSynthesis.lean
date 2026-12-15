import Arithmetic.Rank.Algebraic.RankAlgebraicMatrix

/-!
Given finitely many positive real algebraic weights summing to one,
synthesize one strictly positive integral recurrence whose normalized
eigenvector refines those weights. The contraction bound is uniform.
-/
namespace RankAlgebraic
open Module
noncomputable section

variable {G : Type} [Fintype G] [Nonempty G]

theorem synthesis (g : G → ℝ) (hg : ∀ h, IsAlgebraic ℤ (g h))
    (hp : ∀ h, 0 < g h) (hs : ∑ h, g h = 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Recurrence (G × Fin n × Bool),
      ∀ h, ∑ i, S.v (h,i) = g h := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range g)
  have hfinite : ∀ x ∈ Set.range g, IsIntegral ℚ x := by
    rintro x ⟨h,rfl⟩
    exact isAlgebraic_iff_isIntegral.mp
      ((hg h).extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ))
  letI : Finite (Set.range g) := (Set.finite_range g).to_subtype
  letI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hfinite
  let σ : K →ₐ[ℚ] ℝ := K.val
  let a : G → K := fun h => ⟨g h,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self h)⟩
  have ha : ∑ h, a h = 1 := by
    apply σ.injective
    rw [map_sum,map_one]
    exact hs
  let n := finrank ℚ K
  have hn : 0 < n := finrank_pos
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d : Dual K (Fin n) := Dual.ofBasis (Module.finBasis ℚ K)
  obtain ⟨s,h⟩ := d.positive σ
  obtain ⟨S,hS⟩ := (s.split a ha).matrix σ (s.split_positive σ h a ha hp)
  refine ⟨n,hn,S,fun u => ?_⟩
  simp only [hS,←map_sum,s.split_sum a ha h.sum]
  rfl

end
end RankAlgebraic
