import Arithmetic.Rank.Decidability.RankStrictMonitor
import Arithmetic.Rank.Decidability.RankSigmaComplete

/-!
The monitored family changes only four reader equations in the
polynomial system. Their complete instruction words have fixed labels
independent of the loaded code. All local instructions are unchanged.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section

variable (b : Box Unit)

def watchTest (n : ℕ) (s : Failure (Source b n)) : Word :=
  serialize (name b n) (rel (b.monitor n) s)

set_option maxHeartbeats 2000000 in
theorem watch_global : Primrec (fun n => (globalTests _).map (watchTest b n)) :=
  (Primrec.const ((globalTests _).map (watchTest b 0))).of_eq (fun _ => rfl)

theorem watch_local (n : ℕ) (i : Source b n) :
    (localTests i).map (watchTest b n) = printLocal b n i := rfl

theorem watch_words : Primrec (fun n => (tests b n).map (watchTest b n)) := by
  refine (list_append.comp (watch_global b)
    (list_append.comp (fixed_prim b Finset.univ.toList) (dynamic_prim b))).of_eq ?_
  intro n
  simp [tests,sourceList,List.map_flatMap,List.flatMap_map,watch_local]

namespace Block

def watched : Block b :=
  column b (fun n => Failure (Source b n)) (fun n => rel (b.monitor n))
    (tests b) (covers_tests b) (watch_words b)

def monitor : Block b :=
  let a := watched b
  let c := sum a a
  let d := sum c c
  let t := sum d d
  sum (output b) (sum t (sum t t))

end Block

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem watch_costs (K : Type*) [Field K] (n : ℕ) :
    NCPoly.costs K (matrix ((Block.monitor b).instanceData n)) =
      NCPoly.costs K (Polynomial.objective (b.monitor n)) := by
  classical
  let r : List (Rows (Source b n)) := (Block.monitor b).rows n
  let c : List Cols := (Block.monitor b).cols
  have hr : Covers r := (Block.monitor b).row_cover n
  have hc : Covers c := (Block.monitor b).col_cover
  exact data_costs (cap b n) (name b n) (Polynomial.objective (b.monitor n))
    hr hc (distinct b n) K

end
end RankUniversal.Postfix
