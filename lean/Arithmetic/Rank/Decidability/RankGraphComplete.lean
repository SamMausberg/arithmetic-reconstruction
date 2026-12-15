import Arithmetic.Rank.Decidability.RankGraphFamily
import Arithmetic.Rank.Decidability.RankGraphCompile
import Arithmetic.Rank.Circuits.GateTransfer
import Arithmetic.Rank.Profiles.RootTransfer

/-!
The full primitive-recursive map from postfix polynomial matrices to
finite simple graphs. It preserves the minimum rank profile at every
block size, up to translation by a computable multiple of that size.
The resulting attainment problem is Σ²₀-complete over every field.
-/
universe u
namespace RankUniversal.Graphs
open NCPoly Postfix RankGap.Graph922
noncomputable section

def produce (s : Instance) := GateData.produce (Front.data s)
def base (s : Instance) := GateData.base (Front.data s)

theorem produce_prim : Primrec produce := GateData.primitive.comp Front.primitive
theorem base_prim : Primrec base := GateData.base_primitive.comp Front.primitive

variable (K : Type*) [Field K]

set_option maxHeartbeats 800000 in
theorem profile (s : Instance) : Profile K (matrix s) (graph (produce s)) (base s) := by
  intro n
  obtain ⟨c,hc⟩ := NCPoly.Graph.exists_minimum (matrix s) K n
  refine ⟨c,hc,(Front.encodes s).transfer K ?_ ?_⟩
  · intro A d hd
    have hx := compile_lower (matrix s) A ((Front.approx s A d).mp hd)
    rw [←Front.bound_eq] at hx
    exact (hc.2 ⟨recover (matrix s) A,rfl⟩).trans hx
  · obtain ⟨X,hX⟩ := hc.1
    obtain ⟨Y,hs,hi,_,he⟩ := compile_upper (matrix s) X
    exact ⟨Y,(Front.sat s Y).mpr hs,hi,he.trans hX.symm⟩

theorem effective : Effective K produce base :=
  ⟨produce_prim,fun s => (profile K s).shift⟩

theorem complete : CompleteTwo (Graphs.Problem K) :=
  (effective K).complete

theorem undecidable : ¬ ComputablePred (Graphs.Problem K) :=
  (complete K).undecidable

theorem rationality_hard : HardTwo (Graphs.PropertyAt K RationalValue) :=
  (effective K).rationality_hard

theorem algebraicity_hard : HardTwo (Graphs.PropertyAt K (IsAlgebraic ℤ)) :=
  (effective K).algebraicity_hard

theorem uniform :
    ∃ c f, Primrec c ∧ Primrec₂ f ∧ ∀ (K : Type u) [Field K], UniformFamily K c f :=
  exists_uniform base_prim effective produce_prim

end
end RankUniversal.Graphs
