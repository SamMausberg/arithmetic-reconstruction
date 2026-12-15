import Arithmetic.Rank.Decidability.RankSigmaTablePrim
import Arithmetic.Rank.Decidability.RankSigmaWitness

/-!
Primitive-recursive checking of postfix programs and factorization
certificates. The input code and the certificate are finite lists of
natural numbers and products thereof.
-/
namespace RankUniversal.Postfix
open Primrec

variable {α : Type*} [Primcodable α] (p : ℕ)
  {n cap : α → ℕ} {X S : α → List Table} {t : α → Token} {w : α → Word}

theorem top_prim (hn : Primrec n) (_hc : Primrec cap) (_hx : Primrec X) (hs : Primrec S) :
    Primrec (fun a => (tableOps p (n a) (cap a) (X a)).top (S a)) := by
  have h := option_getD.comp (list_getElem?.comp hs (const 0))
    (Table.nat_prim hn (const 0))
  exact h.of_eq (fun a => by rw [Ops.top,List.getD_eq_getElem?_getD]; rfl)

set_option maxHeartbeats 1400000 in
theorem step_prim (hn : Primrec n) (hc : Primrec cap) (hx : Primrec X) (hs : Primrec S)
    (ht : Primrec t) :
    Primrec (fun a => (tableOps p (n a) (cap a) (X a)).step (S a) (t a)) := by
  have hv := (list_getD ([] : Table)).comp hx (nat_min.comp (snd.comp ht) hc)
  have hnat := Table.nat_prim hn (snd.comp ht)
  have hu := top_prim p hn hc hx hs
  have hu' := top_prim p hn hc hx (list_tail.comp hs)
  have hneg := Table.minus_prim hn hu
  have hadd := Table.plus_prim p hn hu' hu
  have hmul := Table.product_prim p hn hn hu' hu
  have he (i : ℕ) := Primrec.eq.comp (fst.comp ht) (const i)
  have htail := list_tail.comp hs
  have htail' := list_tail.comp htail
  exact Primrec.ite (he 0) (list_cons.comp hv hs)
    (Primrec.ite (he 1) (list_cons.comp hnat hs)
      (Primrec.ite (he 2) (list_cons.comp hneg htail)
        (Primrec.ite (he 3) (list_cons.comp hadd htail') (list_cons.comp hmul htail'))))

theorem run_prim (hn : Primrec n) (hc : Primrec cap) (hx : Primrec X) (hw : Primrec w) :
    Primrec (fun a => (tableOps p (n a) (cap a) (X a)).run (w a)) := by
  have h : Primrec₂ (fun a (z : List Table × Token) =>
      (tableOps p (n a) (cap a) (X a)).step z.1 z.2) :=
    Primrec₂.mk (step_prim p (hn.comp fst) (hc.comp fst) (hx.comp fst)
      (fst.comp snd) (snd.comp snd))
  exact top_prim p hn hc hx (list_foldl hw (const []) h)

variable {s : α → Instance} {u : α → Witness} {i j : α → ℕ}

theorem word_prim (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => word (s a) (i a) (j a)) :=
  (list_getD []).comp ((list_getD []).comp (snd.comp (snd.comp (snd.comp hs))) hi) hj

theorem check_prim (hs : Primrec s) (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun a => check p (s a) (u a) (i a) (j a)) := by
  have hn := fst.comp hu
  have hr := fst.comp (snd.comp hu)
  have hv := snd.comp (snd.comp hu)
  have hu' := snd.comp hv
  have hx := run_prim p hn (fst.comp hs) (fst.comp hv) (word_prim hs hi hj)
  have ha := (list_getD []).comp (fst.comp hu') hi
  have hb := (list_getD []).comp (snd.comp hu') hj
  exact Table.same_prim p hn hx (Table.product_prim p hn hr ha hb)

theorem valid_prim (hs : Primrec s) (hu : Primrec u) :
    PrimrecPred (fun a => Valid p (s a) (u a)) := by
  have hn := nat_lt.comp (const 0) (fst.comp hu)
  have hm := fst.comp (snd.comp hs)
  have hr := fst.comp (snd.comp (snd.comp hs))
  have hrow : PrimrecRel (fun a i => ∀ j < (s a).2.2.1, check p (s a) (u a) i j) := by
    change PrimrecPred (fun z : α × ℕ => ∀ j < (s z.1).2.2.1,
      check p (s z.1) (u z.1) z.2 j)
    apply bounded_prim (hr.comp fst)
    exact check_prim p (hs.comp (fst.comp fst)) (hu.comp (fst.comp fst)) (snd.comp fst) snd
  exact hn.and (bounded_prim hm hrow)

end RankUniversal.Postfix
