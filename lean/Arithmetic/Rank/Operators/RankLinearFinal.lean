import Arithmetic.Rank.Operators.RankLinearTable
import Arithmetic.Rank.Machines.RankCellsFinal

/-!
A single fixed map, all values primitive recursive in characteristic.
The normalized slopes themselves identify subsequences whose limits
have a complete third-level rationality and algebraicity problem.
-/
namespace RankLinear
open RankUniversal RankUniversal.Tape RankUniversal.Postfix Filter
open scoped Topology
noncomputable section

def label {I J : Type*} [Fintype I] [Fintype J] (F : Selector I J) (i : ℕ) :=
  (Cells.precision (slope F i)).unpair.1

theorem cells :
    ∃ (n : ℕ) (F : Selector (Index (Fin n)) (Out (Fin n))) (x : ℕ → ℝ),
      Table F ∧ Primrec (label F) ∧
      (∀ e N, ∃ i ≥ N, label F i = e) ∧
      (∀ e, ∀ U ∈ 𝓝 (x e), ∀ᶠ i in atTop, label F i = e → slope F i ∈ U) ∧
      (∃ N, ∀ i ≥ N, ∀ j ≥ i, label F i = label F j → slope F j ≤ slope F i) ∧
      Cells.CompleteThree (fun e => RationalValue (x e)) ∧
      Cells.CompleteThree (fun e => IsAlgebraic ℤ (x e)) ∧
      (∀ e, Liouville (x e) ↔ ¬ RationalValue (x e)) := by
  obtain ⟨g,x,hg,hr,ha,hl⟩ := Cells.single_graph
  have he : label (build (Graphs.graph g)) = Cells.cell g := by
    funext i
    rw [label,slopes]
    rfl
  refine ⟨g.1,build (Graphs.graph g),x,table hg.effective hg.attained,?_⟩
  rw [he,slopes]
  exact ⟨hg.labels,hg.infinite,hg.converges,hg.decreases,hr,ha,hl⟩

theorem misses :
    ∃ (n : ℕ) (F : Selector (Index (Fin n)) (Out (Fin n))) (x : ℝ),
      Table F ∧ Tendsto (slope F) atTop (𝓝 x) ∧ Drops F ∧
      UpperCE x ∧ ¬LowerCE x ∧ ¬ComputableReal x ∧
      ∀ f : ℕ → ℕ, Computable f → ∀ N, ∃ i ≥ N, 1/4^i < |slope F (f i)-x| := by
  obtain ⟨g,⟨hg,ha,hl⟩,hf,hu,hn,hc,hm⟩ := Tape.Halting.single_graph
  refine ⟨g.1,build (Graphs.graph g),Tape.Halting.x,table hg ha,?_⟩
  rw [Drops,slopes]
  exact ⟨hl,hf,hu,hn,hc,hm⟩

end
end RankLinear
