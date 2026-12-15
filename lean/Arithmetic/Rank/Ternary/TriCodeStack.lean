import Arithmetic.Rank.Ternary.TriCodeTree
import Arithmetic.Rank.Decidability.RankSigmaCheck

/-! Primitive-recursive compilation of a postfix word into a binary script. -/
namespace RankUniversal.Graphs.Three
open Primrec Postfix

theorem wire_prim : Primrec wire :=
  nat_add.comp (Primrec₂.natPair.comp (const 0) .id) (const 2)

theorem litWire_prim : Primrec litWire :=
  wire_prim.comp (Primrec₂.natPair.comp (const 1) .id)

theorem next_prim : Primrec₂ next :=
  Primrec₂.mk (list_cons.comp
    (pair (const false) (pair (litWire_prim.comp fst)
      (pair (const 1) (litWire_prim.comp (nat_add.comp fst (const 1)))))) snd)

theorem lits_prim : Primrec lits := nat_rec₁ _ next_prim

theorem input_prim : Primrec input := pair (Primrec₂.natPair.comp (const 0) .id) (const [])

theorem numeral_prim : Primrec numeral := pair (Primrec₂.natPair.comp (const 1) .id) lits_prim

theorem negative_prim : Primrec negative := by
  have k : Primrec (fun x : Script => Nat.pair 2 x.1) := Primrec₂.natPair.comp (const 2) fst
  exact pair k (list_cons.comp (pair (const false) (pair (wire_prim.comp fst)
    (pair (wire_prim.comp k) (const 0)))) snd)

theorem binary_prim (b : Bool) : Primrec₂ (binary b) := by
  have k : Primrec (fun p : Script × Script =>
      Nat.pair (if b then 4 else 3) (Nat.pair p.1.1 p.2.1)) :=
    Primrec₂.natPair.comp (const _) (Primrec₂.natPair.comp (fst.comp fst) (fst.comp snd))
  exact Primrec₂.mk (pair k (list_cons.comp (pair (const b)
    (pair (wire_prim.comp (fst.comp fst))
    (pair (wire_prim.comp (fst.comp snd)) (wire_prim.comp k))))
    (list_append.comp (snd.comp fst) (snd.comp snd))))

variable {α : Type*} [Primcodable α] {k : α → ℕ} {s : α → List Script}
  {t : α → Token} {w : α → Word}

theorem peek (_hk : Primrec k) (hs : Primrec s) :
    Primrec (fun z => (ops (k z)).top (s z)) :=
  (list_getD (numeral 0)).comp hs (const 0)

set_option maxHeartbeats 1200000 in
theorem process (hk : Primrec k) (hs : Primrec s) (ht : Primrec t) :
    Primrec (fun z => (ops (k z)).step (s z) (t z)) := by
  have h1 := list_tail.comp hs
  have h2 := list_tail.comp h1
  have x := peek hk h1
  have y := peek hk hs
  have bit (i : ℕ) := Primrec.eq.comp (fst.comp ht) (const i)
  exact Primrec.ite (bit 0) (list_cons.comp (input_prim.comp (nat_min.comp (snd.comp ht) hk)) hs)
    (Primrec.ite (bit 1) (list_cons.comp (numeral_prim.comp (snd.comp ht)) hs)
    (Primrec.ite (bit 2) (list_cons.comp (negative_prim.comp y) h1)
    (Primrec.ite (bit 3) (list_cons.comp ((binary_prim false).comp x y) h2)
      (list_cons.comp ((binary_prim true).comp x y) h2))))

theorem script_run (hk : Primrec k) (hw : Primrec w) :
    Primrec (fun z => (ops (k z)).run (w z)) := by
  have hs : Primrec₂ (fun z (r : List Script × Token) => (ops (k z)).step r.1 r.2) :=
    Primrec₂.mk (process (hk.comp fst) (fst.comp snd) (snd.comp snd))
  exact peek hk (list_foldl hw (const []) hs)

theorem read_prim : Primrec₂ Three.read :=
  Primrec₂.mk (script_run (fst.comp fst) (word_prim fst (fst.comp snd) (snd.comp snd)))

end RankUniversal.Graphs.Three
