import Arithmetic.Rank.Decidability.RankGraphCodeData

/-!
Primitive recursiveness of the full front end, including the
coefficient used in the recovery inequality of the graph transfer.
-/
namespace RankUniversal.Graphs.Front
open Primrec Postfix
noncomputable section

theorem symbols_prim : Primrec symbols := by
  have ha : Primrec (fun s : Instance => (List.range (s.1+1)).map input) := list_map (list_range.comp (nat_add.comp fst (const 1)))
    (Primrec₂.mk (input_prim.comp snd))
  have hb : Primrec (fun s : Instance => (forest s).map Prod.fst) := list_map forest_prim (Primrec₂.mk (fst.comp snd))
  have hc : Primrec (fun s : Instance => (pairs s.2.1 s.2.1).map (fun p => lhs p.1 p.2)) := list_map (pairs_prim.comp rows_prim rows_prim)
    (Primrec₂.mk (lhs_prim.comp (fst.comp snd) (snd.comp snd)))
  have hd : Primrec (fun s : Instance => (coords s).map (fun p => rhs p.1 p.2)) := list_map coords_prim (Primrec₂.mk (rhs_prim.comp (fst.comp snd) (snd.comp snd)))
  have he : Primrec (fun s : Instance => (coords s).map (fun p => mid p.1 p.2)) := list_map coords_prim (Primrec₂.mk (mid_prim.comp (fst.comp snd) (snd.comp snd)))
  have hf : Primrec (fun s : Instance => (List.range s.2.1).map out) := list_map (list_range.comp rows_prim) (Primrec₂.mk (out_prim.comp snd))
  exact list_append.comp ha (list_append.comp hb (list_append.comp hc
    (list_append.comp hd (list_append.comp he hf))))

theorem ports_prim : Primrec ports :=
  list_map (list_range.comp rows_prim) (Primrec₂.mk (snd.pair (out_prim.comp snd)))

set_option maxHeartbeats 1200000 in
theorem factor_prim : Primrec₂ factorCode := by
  have h₁ : Primrec (fun z : Instance × (ℕ × ℕ) => z.2.1) := fst.comp snd
  have h₂ : Primrec (fun z : Instance × (ℕ × ℕ) => z.2.2) := snd.comp snd
  have hh := self_prim.comp (fst.comp (entry_prim fst h₁ h₂))
  have hv : Primrec (fun z : Instance × (ℕ × ℕ) =>
      (List.range z.1.2.1).map fun i => (true,some (lhs z.2.1 i),some (mid i z.2.2))) :=
    list_map (list_range.comp (rows_prim.comp (fst (α := Instance) (β := ℕ × ℕ))))
    (Primrec₂.mk (term_prim true
      (option_some.comp (lhs_prim.comp (h₁.comp fst) snd))
      (option_some.comp (mid_prim.comp snd (h₂.comp fst)))))
  exact ((lhs_prim.comp h₁ h₂).pair (list_cons.comp hh hv)).to₂

theorem middle_prim : Primrec middleCode :=
  (mid_prim.comp fst snd).pair (list_cons.comp
    (term_prim false (option_some.comp (mid_prim.comp fst snd)) (const none))
    (list_cons.comp (term_prim true (option_some.comp (out_prim.comp fst))
      (option_some.comp (rhs_prim.comp fst snd))) (const [])))

theorem idem_prim : Primrec idemCode :=
  out_prim.pair (list_cons.comp
    (term_prim false (option_some.comp out_prim) (option_some.comp out_prim))
    (list_cons.comp (term_prim true (option_some.comp out_prim) (const none)) (const [])))

theorem constraints_prim : Primrec constraints :=
  list_append.comp forest_prim (list_append.comp (list_map coords_prim factor_prim)
    (list_append.comp (list_map coords_prim (Primrec₂.mk (middle_prim.comp snd)))
      (list_map (list_range.comp rows_prim) (Primrec₂.mk (idem_prim.comp snd)))))

theorem primitive : Primrec data :=
  symbols_prim.pair (ports_prim.pair (constraints_prim.pair bound_prim))

end
end RankUniversal.Graphs.Front
