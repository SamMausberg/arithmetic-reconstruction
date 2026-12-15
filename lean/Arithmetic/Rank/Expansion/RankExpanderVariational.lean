import Arithmetic.Rank.Expansion.RankExpanderBoundary

/-!
The extremal identity underlying rank expansion, independent of spectral
gap. The lower extremum over admissible scalings need not be attained.
-/

noncomputable section
namespace RankExpander
open Module
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

lemma Stable.map {Y : Submodule ℂ V} (hY : Stable U Y) {S : End ℂ V} (hS : Central U S) :
    Stable U (Y.map S) := by
  rintro i _ ⟨y,hy,rfl⟩
  exact ⟨⟨U i y,(hY i y hy).1,DFunLike.congr_fun (hS i).1.eq _⟩,
    ⟨(U i).adjoint y,(hY i y hy).2,DFunLike.congr_fun (hS i).2.eq _⟩⟩

theorem orbit_iff {X : Submodule ℂ V} {C : ℝ} :
    (∃ Y, Stable U Y ∧ (distance X Y : ℝ) ≤ C) ↔
    ∀ L S, Scale U L S → ∃ Z, Stable U Z ∧ hs2 (proj (X.map S) - proj Z) ≤ C := by
  refine ⟨?_,orbit_round⟩
  rintro ⟨Y,hY,hc⟩ L S hS
  refine ⟨Y.map S,hY.map hS.central,(hs2_proj_le _ _).trans ?_⟩
  rw [distance_map hS.injective]
  exact hc

def orbitBounds (U : ι → End ℂ V) (X : Submodule ℂ V) : Set ℝ :=
  {a | ∃ L S, Scale U L S ∧ ∀ Z, Stable U Z → a ≤ hs2 (proj (X.map S) - proj Z)}

/-- The minimum algebraic distance equals the supremum, over invertible
commutant contractions, of the least projection distance squared. -/
theorem variational (U : ι → End ℂ V) (X : Submodule ℂ V) :
    ∃ Y, Stable U Y ∧ (∀ Z, Stable U Z → distance X Y ≤ distance X Z) ∧
      IsLUB (orbitBounds U X) (distance X Y : ℝ) := by
  obtain ⟨Y,hY,hmin⟩ := nearest U X
  refine ⟨Y,hY,hmin,?_,?_⟩
  · rintro _ ⟨L,S,hS,hb⟩
    obtain ⟨Z,hZ,hc⟩ := (orbit_iff (X := X)).mp ⟨Y,hY,le_rfl⟩ L S hS
    exact (hb _ hZ).trans hc
  · intro b hb
    by_contra! hlt
    have hd : ∀ Z, Stable U Z → defect X Z ≤ defect X Y := by
      intro Z hZ
      have he : (distance X Y : ℝ) ≤ distance X Z := by exact_mod_cast hmin Z hZ
      rw [distance_cast,distance_cast] at he
      linarith
    obtain ⟨a,ha,ha'⟩ := exists_between hlt
    rw [distance_cast] at ha'
    obtain ⟨L,S,hS,hs⟩ := score_approx hd (sub_pos.mpr ha')
    apply ha.not_ge
    apply hb
    refine ⟨L,S,hS,?_⟩
    intro Z hZ
    rw [hs2_proj_sub,← (X.equivMapOfInjective S hS.injective).finrank_eq]
    linarith [hs Z hZ]

end RankExpander
