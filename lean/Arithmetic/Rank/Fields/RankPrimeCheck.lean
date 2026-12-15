import Arithmetic.Rank.Fields.RankPrimeTables

/-!
Uniform primitive recursion in the characteristic for all postfix
operations and for the comparison of two factorization certificates.
-/
namespace RankUniversal.Calendar.Variable
open Primrec Postfix

variable {α : Type*} [Primcodable α] {p : α → ℕ} (hp : Primrec p)
  {n cap : α → ℕ} {X S : α → List Table} {t : α → Token} {w : α → Word}

include hp

omit hp in
theorem vtop (hn : Primrec n) (_hc : Primrec cap) (_hx : Primrec X) (hs : Primrec S) :
    Primrec (fun a => (tableOps (p a) (n a) (cap a) (X a)).top (S a)) := by
  have h := option_getD.comp (list_getElem?.comp hs (const 0))
    (Table.nat_prim hn (const 0))
  exact h.of_eq (fun a => by rw [Ops.top,List.getD_eq_getElem?_getD]; rfl)

set_option maxHeartbeats 1400000 in
theorem vstep (hn : Primrec n) (hc : Primrec cap) (hx : Primrec X) (hs : Primrec S)
    (ht : Primrec t) :
    Primrec (fun a => (tableOps (p a) (n a) (cap a) (X a)).step (S a) (t a)) := by
  have hv := (list_getD ([] : Table)).comp hx (nat_min.comp (snd.comp ht) hc)
  have hnat := Table.nat_prim hn (snd.comp ht)
  have hu := vtop (p := p) hn hc hx hs
  have hu' := vtop (p := p) hn hc hx (list_tail.comp hs)
  have hneg := Table.minus_prim hn hu
  have hadd := plus hp hn hu' hu
  have hmul := product hp hn hn hu' hu
  have he (i : ℕ) := Primrec.eq.comp (fst.comp ht) (const i)
  have htail := list_tail.comp hs
  have htail' := list_tail.comp htail
  exact Primrec.ite (he 0) (list_cons.comp hv hs)
    (Primrec.ite (he 1) (list_cons.comp hnat hs)
      (Primrec.ite (he 2) (list_cons.comp hneg htail)
        (Primrec.ite (he 3) (list_cons.comp hadd htail') (list_cons.comp hmul htail'))))

theorem vrun (hn : Primrec n) (hc : Primrec cap) (hx : Primrec X) (hw : Primrec w) :
    Primrec (fun a => (tableOps (p a) (n a) (cap a) (X a)).run (w a)) := by
  have h : Primrec₂ (fun a (z : List Table × Token) =>
      (tableOps (p a) (n a) (cap a) (X a)).step z.1 z.2) :=
    Primrec₂.mk (vstep (hp.comp fst) (hn.comp fst) (hc.comp fst) (hx.comp fst)
      (fst.comp snd) (snd.comp snd))
  exact vtop (p := p) hn hc hx (list_foldl hw (const []) h)

variable {s : α → Instance} {u : α → Witness} {i j : α → ℕ}

theorem vcheck (hs : Primrec s) (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun a => check (p a) (s a) (u a) (i a) (j a)) := by
  have hn := fst.comp hu
  have hr := fst.comp (snd.comp hu)
  have hv := snd.comp (snd.comp hu)
  have hu' := snd.comp hv
  have hx := vrun hp hn (fst.comp hs) (fst.comp hv) (word_prim hs hi hj)
  have ha := (list_getD []).comp (fst.comp hu') hi
  have hb := (list_getD []).comp (snd.comp hu') hj
  exact same hp hn hx (product hp hn hr ha hb)

theorem vvalid (hs : Primrec s) (hu : Primrec u) :
    PrimrecPred (fun a => Valid (p a) (s a) (u a)) := by
  have hn := nat_lt.comp (const 0) (fst.comp hu)
  have hm := fst.comp (snd.comp hs)
  have hr := fst.comp (snd.comp (snd.comp hs))
  have hrow : PrimrecRel (fun a i => ∀ j < (s a).2.2.1, check (p a) (s a) (u a) i j) := by
    change PrimrecPred (fun z : α × ℕ => ∀ j < (s z.1).2.2.1,
      check (p z.1) (s z.1) (u z.1) z.2 j)
    apply bounded_prim (hr.comp fst)
    exact vcheck (hp.comp (fst.comp fst)) (hs.comp (fst.comp fst)) (hu.comp (fst.comp fst)) (snd.comp fst) snd
  exact hn.and (bounded_prim hm hrow)

theorem vtest {v : α → Witness} (hs : Primrec s) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun a => test (p a) (s a) (u a) (v a)) :=
  (vvalid hp hs hu).and ((vvalid hp hs hv).not.or
    (nat_le.comp (nat_mul.comp (fst.comp (snd.comp hu)) (fst.comp hv))
      (nat_mul.comp (fst.comp (snd.comp hv)) (fst.comp hu))))

end RankUniversal.Calendar.Variable
