import Arithmetic.Rank.Decidability.RankSigmaBlocks

/-!
Second-level completeness of finite attainment for arbitrary matrices
of noncommutative polynomials. Input numbers decode total postfix
syntax. A single reduction works over all fields, including finite ones.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine
noncomputable section

variable (b : Box Unit) (K : Type*) [Field K]

def reduce (n : ℕ) := Encodable.encode ((Block.objective b).instanceData n)

theorem reduce_prim : Primrec (reduce b) :=
  Primrec.encode.comp (Block.objective b).instance_prim

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem reduce_costs (n : ℕ) :
    NCPoly.costs K (matrix ((Block.objective b).instanceData n)) =
      NCPoly.costs K (b.problem n) := by
  classical
  let r : List (Rows (Source b n)) := (Block.objective b).rows n
  let c : List Cols := (Block.objective b).cols
  have hr : Covers r := (Block.objective b).row_cover n
  have hc : Covers c := (Block.objective b).col_cover
  exact data_costs (cap b n) (name b n) (b.problem n) hr hc (distinct b n) K

theorem reduce_iff (n : ℕ) :
    Problem K (reduce b n) ↔ Attains (K := K) (b.problem n) := by
  rw [reduce,encoded_iff]
  unfold Attains
  rw [reduce_costs]

theorem reduces : (fun n => Attains (K := K) (b.problem n)) ≤₀ Problem K :=
  ⟨reduce b,(reduce_prim b).to_comp,fun n => (reduce_iff b K n).symm⟩

theorem complete : CompleteTwo (Problem K) := by
  obtain ⟨b,hb⟩ := Box.exists_universal
  exact ⟨upper K,fun Q hQ => ((hb.complete K).2 Q hQ).trans (reduces b K)⟩

theorem undecidable : ¬ ComputablePred (Problem K) := (complete K).undecidable

end
end RankUniversal.Postfix
