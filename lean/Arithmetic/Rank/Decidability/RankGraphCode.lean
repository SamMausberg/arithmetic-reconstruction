import Arithmetic.Rank.Ternary.TriProduce
import Arithmetic.Rank.Decidability.RankSigmaPostfix

/-!
The graph input code is a natural number followed by a finite list
of ordered pairs. Each pair forbids its two directions, and loops
are always absent. Extraneous indices and duplicate pairs are harmless.
-/
namespace RankUniversal.Graphs

abbrev GraphInput := ℕ × List (ℕ × ℕ)

def make (s : GraphInput) : RankGap.Ternary.Export.GraphCode :=
  ⟨s.1,s.2⟩

def graph (s : GraphInput) : SimpleGraph (Fin s.1) := (make s).graph

theorem adjacent (s : GraphInput) (i j : Fin s.1) :
    (graph s).Adj i j ↔ i ≠ j ∧ (i.val,j.val) ∉ s.2 ∧ (j.val,i.val) ∉ s.2 :=
  ⟨of_decide_eq_true,decide_eq_true⟩

end RankUniversal.Graphs
