import Arithmetic.Rank.Pairs.RankTwistRawTests

/-! The eleven ordinary rank tests form a primitive recursive list. -/
namespace RankStar.Raw
open RankHom RankIneq RankIneq.Triples RankUniversal.Graphs Primrec

theorem only_prim (t : ℕ) : Primrec (only t) :=
  list_map (PR.filter Primrec.id (Primrec₂.mk ((Primrec.eq.comp (fst.comp snd) (const t)).decide)))
    (Primrec₂.mk ((const 0).pair (snd.comp snd)))

theorem diag_prim : Primrec diag :=
  list_map list_range (Primrec₂.mk ((const 0).pair (snd.pair snd)))

variable {E : Type} [Primcodable E] {n : E → ℕ} {S T : E → Support}
theorem nonsingular_prim (hn : Primrec n) (hs : Primrec S) (ht : Primrec T) :
    Primrec (fun e => nonsingular (n e) (S e) (T e)) :=
  task_prim.comp (hn.pair ((hs.pair ht).pair ((diag_prim.comp hn).pair (const []))))

theorem tests_prim (hn : Primrec n) (hs : Primrec S) : Primrec (fun e => tests (n e) (S e)) :=
  have hx := (only_prim 0).comp hs
  have hy := (only_prim 1).comp hs
  have hi := diag_prim.comp hn
  list_cons.comp (nonsingular_prim hn hx (const []))
    (list_cons.comp (nonsingular_prim hn hy (const []))
    (list_cons.comp (nonsingular_prim hn hx hi)
    (list_cons.comp (nonsingular_prim hn hy hi)
    (list_cons.comp (nonsingular_prim hn hy hx) (const [])))))

theorem checks_prim : Primrec checks :=
  list_cons.comp (Pairs.comparison_prim.comp (fst.pair
    (((fst.comp snd).pair (const [])).pair ((snd.comp snd).pair (const [])))))
    (list_append.comp (tests_prim fst (fst.comp snd)) (tests_prim fst (snd.comp snd)))

end RankStar.Raw
