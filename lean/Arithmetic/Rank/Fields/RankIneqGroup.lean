import Arithmetic.Rank.Fields.RankIneqModular
import Arithmetic.Rank.Comparisons.RankModRelative
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The promised domain of modular representations is preserved at all
characteristics by the effective signed rendering. -/
namespace RankIneq.Pairs
open RankUniversal Triples RankHom RankLoop Display Primrec
noncomputable section
variable (K : Type) [Field K]

def Modular (s : Signed) :=
  RankMod.Modular (read K s.1 s.2.1) ∧ RankMod.Modular (read K s.1 s.2.2)

def GroupOrder (s : Signed) :=
  RankMod.GroupOrder (read K s.1 s.2.1) (read K s.1 s.2.2)

def Binary (s : Signed) := s.2.1.2 = [] ∧ s.2.2.2 = []

theorem binary_loops (s : Code) : Binary (loops s) := by
  simp [Binary,loops,render,list,negative]

theorem relabel_group {D E : Type} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] (e : D ≃ E) (M : Pair D K) (h : RankMod.Modular M) :
    RankMod.Modular (relabel e M) := by
  let f := Matrix.reindexAlgEquiv K K e
  change f (M 0) ^ 3 = 1 ∧ f (M 1) ^ 2 = 1
  rw [← map_pow,← map_pow,h.1,h.2,map_one]
  exact ⟨rfl,rfl⟩

theorem modular_group (s : Code) : Modular K (group s) := by
  simp only [Modular,group,render,group_read]
  exact ⟨relabel_group K _ _ (RankMod.modular _),relabel_group K _ _ (RankMod.modular _)⟩

theorem group_iff {s : Signed} (h : Modular K s) :
    GroupOrder K s ↔ Ordered K s := Laws.group_order _ h.1

theorem group_reduction (s : Code) :
    GroupOrder K (group s) ↔ RankHom.Dominates K s :=
  (group_iff K (modular_group K s)).trans (group_order K s)

theorem complete : CompleteRE (fun s => ¬ Ordered K s) := by
  refine ⟨upper K,fun p h => ((RankHom.complete K).2 p h).trans
    ⟨loops,loops_prim.to_comp,?_⟩⟩
  exact fun s => not_congr (loop_order K s).symm

theorem tests_complete : CompleteRE (fun s => ¬ Tested K s) := by
  refine ⟨(upper K).of_eq (fun s => (not_congr (tests K s)).symm),?_⟩
  intro p h
  obtain ⟨f,hf,he⟩ := (complete K).2 p h
  exact ⟨f,hf,fun x => (he x).trans (not_congr (tests K (f x))).symm⟩

theorem hard : ∃ f g : ℕ → Signed, Primrec f ∧ Primrec g ∧
    (∀ e, Binary (f e)) ∧
    ∀ (L : Type) [Field L] e, Modular L (g e) ∧
      (Ordered L (f e) ↔ ¬ Halt e) ∧
      (Tested L (f e) ↔ ¬ Halt e) ∧
      (GroupOrder L (g e) ↔ ¬ Halt e) ∧
      (Tested L (g e) ↔ ¬ Halt e) := by
  refine ⟨loops ∘ reduce,group ∘ reduce,loops_prim.comp reduce_prim,group_prim.comp reduce_prim,
    fun _ => binary_loops _,?_⟩
  intro L _ e
  simp only [Function.comp_apply,tests,group_reduction,loop_order,group_order,reduce_iff,
    iff_self,and_true]
  exact modular_group L _

end
end RankIneq.Pairs
