import Arithmetic.Rank.Fields.RankIneqTriples
import Arithmetic.Rank.Comparisons.RankHomReduction

/-!
Hom order for square binary triples and universal rank comparison for
noncommutative polynomial matrices are both co-RE complete.
-/
namespace RankIneq.Triples
open RankUniversal RankUniversal.Postfix RankHom Primrec

variable {α : Type} [Primcodable α] {t i j n : α → ℕ} {L : α → Support} {S : α → Signs}

theorem token_prim (hL : Primrec L) (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => token (L a) (t a) (i a) (j a) :=
  Primrec.ite (Graphs.membership_prim hL (ht.pair (hi.pair hj)))
    (Graphs.PR.singleton ((const 0).pair ht)) (const [(1,0)])

theorem code_prim (hS : Primrec S) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => code (S a) (i a) (j a) :=
  Graphs.Strict.sumWords_prim.comp (list_map (const (List.range 3)) (Primrec₂.mk
    (list_append.comp (list_append.comp
      (token_prim (fst.comp (hS.comp fst)) snd (hi.comp fst) (hj.comp fst))
      (token_prim (snd.comp (hS.comp fst)) snd (hi.comp fst) (hj.comp fst))) (const [(2,0),(3,0)]))))

theorem frame_prim (hn : Primrec n) (hS : Primrec S) :
    Primrec fun a => frame (n a) (S a) :=
  hn.pair (hn.pair (list_map (list_range.comp hn) (Primrec₂.mk
    (list_map (list_range.comp (hn.comp fst))
      (Primrec₂.mk (code_prim (hS.comp (fst.comp fst)) (snd.comp fst) snd))))))

theorem task_prim : Primrec task :=
  (const 2).pair ((frame_prim fst (fst.comp snd)).pair (frame_prim fst (snd.comp snd)))

def binary (s : Code) : Input := task (s.1,(s.2.1,[]),(s.2.2,[]))

theorem binary_prim : Primrec binary :=
  task_prim.comp (fst.pair (((fst.comp snd).pair (const [])).pair
    ((snd.comp snd).pair (const []))))

theorem binary_spec (K : Type*) [Field K] (s : Code) :
    Holds K (binary s) ↔ Dominates K s := by
  have he (L : Support) :
      coeff K s.1 (L,[]) = RankHom.cast K (decode s.1 L) := by
    funext t
    ext i j
    simp [coeff,cast_decode,sign]
  simp only [binary,holds,he,Dominates,first,second]

end RankIneq.Triples

namespace RankHom
open RankUniversal RankIneq RankIneq.Triples

theorem upper (K : Type*) [Field K] : REPred fun s => ¬ Dominates K s :=
  (re_precompose (RankIneq.upper K) binary_prim.to_comp).of_eq fun s =>
    not_congr (binary_spec K s)

theorem complete (K : Type*) [Field K] : CompleteRE (fun s => ¬ Dominates K s) := by
  refine ⟨upper K,fun _ h => (reduces_halt h).trans ⟨reduce,reduce_prim.to_comp,?_⟩⟩
  intro e
  change Halt e ↔ ¬ Dominates K (reduce e)
  rw [reduce_iff,not_not]

end RankHom

namespace RankIneq
open RankUniversal Triples

theorem complete (K : Type*) [Field K] : CompleteRE (fun s => ¬ Holds K s) := by
  refine ⟨upper K,fun p h => ((RankHom.complete K).2 p h).trans
    ⟨binary,binary_prim.to_comp,?_⟩⟩
  exact fun s => not_congr (binary_spec K s).symm

end RankIneq
