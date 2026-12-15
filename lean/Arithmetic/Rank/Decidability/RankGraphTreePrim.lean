import Arithmetic.Rank.Decidability.RankGraphTree
import Arithmetic.Rank.Decidability.RankSigmaCheck

/-!
The list-valued postfix evaluation is primitive recursive, including
for malformed words. This uses the same default conventions as matrix
decoding and certificate checking.
-/
namespace RankUniversal.Graphs.Front
open Primrec Postfix
noncomputable section

variable {α β : Type*} [Primcodable α] [Primcodable β]
  {i j k : α → ℕ} {u : α → List GateTerm} {l : α → List Named}
  {a b : α → Report}

theorem input_prim : Primrec input := Primrec₂.natPair.comp (const 0) Primrec.id
theorem wire_prim : Primrec wireName := Primrec₂.natPair.comp (const 1) Primrec.id
theorem out_prim : Primrec out := Primrec₂.natPair.comp (const 5) Primrec.id

theorem lhs_prim : Primrec₂ lhs :=
  (Primrec₂.natPair.comp (const 2) (Primrec₂.natPair.comp fst snd)).to₂
theorem rhs_prim : Primrec₂ rhs :=
  (Primrec₂.natPair.comp (const 3) (Primrec₂.natPair.comp fst snd)).to₂
theorem mid_prim : Primrec₂ mid :=
  (Primrec₂.natPair.comp (const 4) (Primrec₂.natPair.comp fst snd)).to₂

theorem term_prim (b : Bool) {x y : α → Option ℕ} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => (b,x z,y z)) := (const b).pair (hx.pair hy)

theorem self_prim : Primrec self := term_prim false (option_some.comp wire_prim) (const none)

theorem record_prim (hi : Primrec i) (hj : Primrec j) (hu : Primrec u) (hl : Primrec l) :
    Primrec (fun z => record (i z) (j z) (u z) (l z)) :=
  hi.pair (hj.pair (list_cons.comp
    ((wire_prim.comp hi).pair (list_cons.comp (self_prim.comp hi) hu)) hl))

theorem replicate_prim {x : α → β} (hi : Primrec i) (hx : Primrec x) :
    Primrec (fun z => List.replicate (i z) (x z)) :=
  (list_map (g := fun z (_ : ℕ) => x z) (list_range.comp hi) (Primrec₂.mk (hx.comp fst))).of_eq
    (fun z => by simp [List.map_const'])

theorem var_prim : Primrec varReport :=
  record_prim (Primrec₂.natPair.comp (const 0) Primrec.id) (const 1)
    (list_cons.comp (term_prim true (option_some.comp input_prim) (const none)) (const []))
    (const [])

theorem nat_prim : Primrec natReport :=
  record_prim (Primrec₂.natPair.comp (const 1) Primrec.id) (const 1)
    (replicate_prim Primrec.id (const (true,none,none))) (const [])

theorem neg_prim : Primrec negReport :=
  record_prim (Primrec₂.natPair.comp (const 2) fst)
    (nat_add.comp (fst.comp snd) (const 1))
    (list_cons.comp (term_prim false (option_some.comp (wire_prim.comp fst)) (const none))
      (const [])) (snd.comp snd)

theorem add_prim (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => addReport (a z) (b z)) :=
  record_prim (Primrec₂.natPair.comp (const 3)
      (Primrec₂.natPair.comp (fst.comp ha) (fst.comp hb)))
    (nat_add.comp (nat_add.comp (fst.comp (snd.comp ha)) (fst.comp (snd.comp hb))) (const 1))
    (list_cons.comp (term_prim true (option_some.comp (wire_prim.comp (fst.comp ha))) (const none))
      (list_cons.comp (term_prim true (option_some.comp (wire_prim.comp (fst.comp hb))) (const none))
        (const []))) (list_append.comp (snd.comp (snd.comp ha)) (snd.comp (snd.comp hb)))

theorem mul_prim (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => mulReport (a z) (b z)) :=
  record_prim (Primrec₂.natPair.comp (const 4)
      (Primrec₂.natPair.comp (fst.comp ha) (fst.comp hb)))
    (nat_add.comp (nat_add.comp (fst.comp (snd.comp ha)) (fst.comp (snd.comp hb))) (const 1))
    (list_cons.comp (term_prim true (option_some.comp (wire_prim.comp (fst.comp ha)))
      (option_some.comp (wire_prim.comp (fst.comp hb)))) (const []))
    (list_append.comp (snd.comp (snd.comp ha)) (snd.comp (snd.comp hb)))

variable {t : α → Token} {S : α → List Report} {w : α → Word} {s : α → Instance}

theorem top_prim (_hk : Primrec k) (hs : Primrec S) :
    Primrec (fun z => (reportOps (k z)).top (S z)) := by
  exact (list_getD (natReport 0)).comp hs (const 0)

set_option maxHeartbeats 1400000 in
theorem step_prim (hk : Primrec k) (hs : Primrec S) (ht : Primrec t) :
    Primrec (fun z => (reportOps (k z)).step (S z) (t z)) := by
  have hu := top_prim hk hs
  have hv := top_prim hk (list_tail.comp hs)
  have hh (r : ℕ) := Primrec.eq.comp (fst.comp ht) (const r)
  have hd := list_tail.comp hs
  have hd' := list_tail.comp hd
  exact Primrec.ite (hh 0) (list_cons.comp (var_prim.comp (nat_min.comp (snd.comp ht) hk)) hs)
    (Primrec.ite (hh 1) (list_cons.comp (nat_prim.comp (snd.comp ht)) hs)
      (Primrec.ite (hh 2) (list_cons.comp (neg_prim.comp hu) hd)
        (Primrec.ite (hh 3) (list_cons.comp (add_prim hv hu) hd')
          (list_cons.comp (mul_prim hv hu) hd'))))

theorem run_prim (hk : Primrec k) (hw : Primrec w) :
    Primrec (fun z => (reportOps (k z)).run (w z)) := by
  have h : Primrec₂ (fun z (r : List Report × Token) =>
      (reportOps (k z)).step r.1 r.2) :=
    Primrec₂.mk (step_prim (hk.comp fst) (fst.comp snd) (snd.comp snd))
  exact top_prim hk (list_foldl hw (const []) h)

theorem entry_prim (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => entry (s z) (i z) (j z)) :=
  run_prim (fst.comp hs) (word_prim hs hi hj)

end
end RankUniversal.Graphs.Front
