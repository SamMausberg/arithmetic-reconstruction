import Arithmetic.Rank.Fields.RankIneqPrint
import Arithmetic.Rank.Decidability.RankStrictCompiler
import Arithmetic.Rank.Decidability.RankGraphTreePrim
namespace RankIneq
open RankUniversal RankUniversal.Postfix Primrec
variable {α : Type*} [Primcodable α] {c i j k : α → ℕ} {a b : α → Frame}

theorem norm_prim (hc : Primrec c) (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun z => norm (c z) (a z) (i z) (j z) :=
  normal_prim hc (word_prim (hc.pair ha) hi hj)

theorem term_prim (hc : Primrec c) (ha : Primrec a) (hi : Primrec i) (hj : Primrec j)
    (hk : Primrec k) : Primrec fun z => term (c z) (a z) (i z) (j z) (k z) :=
  list_append.comp (norm_prim hc ha hi hk) (list_cons.comp ((const 0).pair
    (nat_add.comp (nat_add.comp hc (const 1)) (Primrec₂.natPair.comp hk hj))) (const [(4,0)]))

theorem diff_prim (hc : Primrec c) (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun z => diff (c z) (a z) (i z) (j z) :=
  list_append.comp (list_append.comp (Primrec.ite (Primrec.eq.comp hi hj)
    (const [(1,1)]) (const [(1,0)]))
    (Graphs.Strict.sumWords_prim.comp (list_map (list_range.comp (fst.comp (snd.comp ha)))
      (Primrec₂.mk (term_prim (hc.comp fst) (ha.comp fst) (hi.comp fst)
        (hj.comp fst) snd))))) (const [(2,0),(3,0)])

theorem top_row_prim (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) :
    Primrec fun z => (List.range (a z).2.1).map (norm (c z) (a z) (i z)) ++
      List.replicate (b z).1 [(1,0)] :=
  list_append.comp (list_map (list_range.comp (fst.comp (snd.comp ha)))
    (Primrec₂.mk (norm_prim (hc.comp fst) (ha.comp fst) (hi.comp fst) snd)))
      (Graphs.Front.replicate_prim (fst.comp hb) (const [(1,0)]))

theorem bot_row_prim (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) :
    Primrec fun z => List.replicate (a z).2.1 [(1,0)] ++
      (List.range (b z).1).map (diff (c z) (b z) (i z)) :=
  list_append.comp (Graphs.Front.replicate_prim (fst.comp (snd.comp ha)) (const [(1,0)]))
    (list_map (list_range.comp (fst.comp hb))
      (Primrec₂.mk (diff_prim (hc.comp fst) (hb.comp fst) (hi.comp fst) snd)))

theorem top_grid_prim (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => (List.range (a z).1).map fun i =>
      (List.range (a z).2.1).map (norm (c z) (a z) i) ++
        List.replicate (b z).1 [(1,0)]) :=
  list_map (list_range.comp (fst.comp ha))
    (Primrec₂.mk (top_row_prim (hc.comp fst) (ha.comp fst) (hb.comp fst) snd))

theorem bot_grid_prim (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => (List.range (b z).1).map fun i =>
      List.replicate (a z).2.1 [(1,0)] ++
        (List.range (b z).1).map (diff (c z) (b z) i)) :=
  list_map (list_range.comp (fst.comp hb))
    (Primrec₂.mk (bot_row_prim (hc.comp fst) (ha.comp fst) (hb.comp fst) snd))

theorem primitive : Primrec system := by
  have hc : Primrec fun s : Input => s.1 := fst
  have ha : Primrec fun s : Input => s.2.1 := fst.comp snd
  have hb : Primrec fun s : Input => s.2.2 := snd.comp snd
  have ht := nat_add.comp (nat_add.comp hc (const 1))
    (Primrec₂.natPair.comp (fst.comp (snd.comp hb)) (fst.comp hb))
  have hu := top_grid_prim hc ha hb
  have hv := bot_grid_prim hc ha hb
  exact ht.pair ((nat_add.comp (fst.comp ha) (fst.comp hb)).pair
    ((nat_add.comp (fst.comp (snd.comp ha)) (fst.comp hb)).pair (list_append.comp hu hv)))

end RankIneq
