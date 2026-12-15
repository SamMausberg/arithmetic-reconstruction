import Arithmetic.Rank.Ternary.TriCodeEdges

/-! The numbered graph of a supported circuit is a primitive recursive output. -/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary

section
open Primrec

theorem args_prim : Primrec args :=
  list_cons.comp (fst.comp (snd.comp snd))
    (list_cons.comp (fst.comp (snd.comp (snd.comp snd)))
      (PR.singleton (snd.comp (snd.comp (snd.comp snd)))))

theorem atoms_prim : Primrec atoms :=
  list_cons.comp (const 0) (list_cons.comp (const 1) (PR.bind .id args_prim))

theorem vertices_prim : Primrec vertices := by
  have t : Primrec (fun L : Program => L.map Prod.fst) := PR.map .id fst
  have m (i : ℕ) : Primrec (Prod.mk i : ℕ → Vertex) := pair (const i) .id
  exact list_append.comp (const _) (list_append.comp (PR.map atoms_prim (m 1))
    (list_append.comp (PR.map atoms_prim (m 2)) (list_append.comp (PR.map atoms_prim (m 3))
      (list_append.comp (PR.map t (m 4)) (list_append.comp (PR.map t (m 5)) (PR.map t (m 6)))))))

theorem atomArcs_prim : Primrec atomArcs := by
  have m (i : ℕ) : Primrec (Prod.mk i : ℕ → Vertex) := pair (const i) .id
  exact list_cons.comp (pair (const _) (m 1)) (list_cons.comp (pair (const _) (m 1))
    (list_cons.comp (pair (const _) (m 2)) (list_cons.comp (pair (const _) (m 3))
      (list_cons.comp (pair (const _) (m 2)) (list_cons.comp (pair (const _) (m 3))
        (list_cons.comp (pair (m 1) (m 2)) (PR.singleton (pair (m 1) (m 3)))))))))

theorem gateArcs_prim : Primrec gateArcs := by
  have m (i : ℕ) : Primrec (fun t : Line => (i,t.1)) := pair (const i) fst
  have a : Primrec (fun t : Line => t.2.2) := snd.comp snd
  have x := fst.comp a
  have y := fst.comp (snd.comp a)
  have z := snd.comp (snd.comp a)
  have b : PrimrecPred (fun t : Line => t.2.1 = true) := Primrec.eq.comp (fst.comp snd) (const true)
  exact list_append.comp
    (list_cons.comp (pair (m 4) (pair (const 2) (Primrec.ite b z x)))
      (list_cons.comp (pair (m 4) (pair (const 3) (Primrec.ite b x z)))
      (list_cons.comp (pair (m 5) (pair (const 2) (Primrec.ite b y (const 0))))
      (list_cons.comp (pair (m 5) (pair (const 3) (Primrec.ite b (const 1) y)))
      (list_cons.comp (pair (m 5) (m 6)) (PR.singleton (pair (m 4) (m 6))))))))
    (Primrec.ite b (list_cons.comp (pair (const _) (m 6))
      (PR.singleton (pair (const _) (m 6)))) (PR.singleton (pair (const _) (m 6))))

theorem arcs_prim : Primrec arcs :=
  list_append.comp (const _) (list_append.comp (const _)
    (list_append.comp (PR.bind atoms_prim atomArcs_prim) (PR.bind .id gateArcs_prim)))

theorem adj_prim : Primrec (fun x : Program × Vertex × Vertex => adj x.1 x.2.1 x.2.2) :=
  ((Primrec.eq.comp (fst.comp snd) (snd.comp snd)).not.and
    ((PR.member snd (arcs_prim.comp fst)).not.and
      (PR.member (pair (snd.comp snd) (fst.comp snd)) (arcs_prim.comp fst)).not)).decide

theorem produce_prim : Primrec produce :=
  Encoder.render_prim (e := adj) vertices_prim adj_prim

end

theorem Represents.rank {Γ E : Type*} [Fintype E] {L : Program} {D : Circuit Γ E}
    (h : Represents L D) (K : Type*) [Field K] (N : ℕ) :
    RankGap.Graph922.rankSet K (RankGap.Ternary.graph (Support.small D)) N =
      RankGap.Graph922.rankSet K (graph (produce L)) N :=
  Encoder.rendered_rank (listsVertices h.v h.eqId h.support_atoms (h.lines.map Prod.fst))
    (name_inj _ _ h.v_inj h.eqs_inj)
    (edge_iff _ _ _ h.support_atoms h.small_lines h.v_inj h.eqs_inj) K N

end RankUniversal.Graphs.Three
