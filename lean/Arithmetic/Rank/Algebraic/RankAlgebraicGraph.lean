import Arithmetic.Rank.Algebraic.RankAlgebraicClassification
import Arithmetic.Rank.Profiles.RootInfimum

/-!
Composition with the unit-coefficient graph transfer. All choices of
the finite graph and the integer translation precede the choice of
coefficient field.
-/
namespace RankAlgebraic
open NCPoly RankGap.Graph922

theorem graph_algebraic {x : ℝ} (ha : IsAlgebraic ℤ x) (hx : 0 ≤ x) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (b : ℕ),
      ∀ (K : Type*) [Field K], fractionalHaemers K G = (b:ℝ)+x := by
  obtain ⟨I,T,hI,hT,f,hf⟩ := (classification ha).mpr hx
  let F := diagonal f
  exact ⟨Graph.Nodes F,Graph.nodeFintype F,Graph.graph F,Graph.base F,
    fun K _ => Graph.value F K (hf K)⟩

end RankAlgebraic
