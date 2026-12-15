import Arithmetic.Rank.Decidability.RankSigmaUpper

/-!
The arithmetic of the coefficient certificates is primitive recursive
even when the characteristic is part of the input.
-/
namespace RankUniversal.Calendar.Variable
open Primrec Coeff Table

variable {α : Type*} [Primcodable α] {p n r : α → ℕ}
  {t : α → Signed} {x y : α → Scalar} {A B : α → Table}

theorem zero (hp : Primrec p) (ht : Primrec t) :
    PrimrecPred (fun z => iszero (p z) (t z)) :=
  Primrec.eq.comp (nat_mod.comp (fst.comp ht) hp) (nat_mod.comp (snd.comp ht) hp)

theorem denom (hp : Primrec p) (hx : Primrec x) :
    Primrec (fun z => den (p z) (x z)) :=
  Primrec.ite (zero hp (snd.comp hx)) (const unit) (snd.comp hx)

theorem add (hp : Primrec p) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Coeff.add (p z) (x z) (y z)) :=
  (Coeff.plus_prim.comp (times_prim.comp (fst.comp hx) (denom hp hy))
    (times_prim.comp (fst.comp hy) (denom hp hx))).pair
      (times_prim.comp (denom hp hx) (denom hp hy))

theorem mul (hp : Primrec p) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Coeff.mul (p z) (x z) (y z)) :=
  (times_prim.comp (fst.comp hx) (fst.comp hy)).pair
    (times_prim.comp (denom hp hx) (denom hp hy))

theorem equal (hp : Primrec p) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun z => Coeff.equal (p z) (x z) (y z)) :=
  zero hp (Coeff.plus_prim.comp (times_prim.comp (fst.comp hx) (denom hp hy))
    (neg_prim.comp (times_prim.comp (fst.comp hy) (denom hp hx))))

theorem sum (hp : Primrec p) {f : α → ℕ → Scalar} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => Table.sum (p x) (n x) (f x)) :=
  nat_rec' (h := fun x s => Coeff.add (p x) s.2 (f x s.1)) hn (const (num 0))
    (Primrec₂.mk (add (hp.comp fst) (snd.comp snd) (hf.comp fst (fst.comp snd))))

theorem plus (hp : Primrec p) (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) :
    Primrec (fun x => Table.plus (p x) (n x) (A x) (B x)) :=
  tab_prim (f := fun x i j => Coeff.add (p x) (entry (A x) i j) (entry (B x) i j)) hn
    (add (hp.comp (fst.comp fst)) (entry_prim (ha.comp (fst.comp fst)) (snd.comp fst) snd)
      (entry_prim (hb.comp (fst.comp fst)) (snd.comp fst) snd))

theorem product (hp : Primrec p) (hn : Primrec n) (hr : Primrec r)
    (ha : Primrec A) (hb : Primrec B) :
    Primrec (fun x => Table.product (p x) (n x) (r x) (A x) (B x)) := by
  apply tab_prim (f := fun x i j => Table.sum (p x) (r x)
    (fun l => Coeff.mul (p x) (entry (A x) i l) (entry (B x) l j))) hn
  apply sum (hp.comp (fst.comp fst)) (hr.comp (fst.comp fst))
  apply Primrec₂.mk
  exact mul (hp.comp (fst.comp (fst.comp fst)))
    (entry_prim (ha.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (entry_prim (hb.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))

theorem same (hp : Primrec p) (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) :
    PrimrecPred (fun x => Table.same (p x) (n x) (A x) (B x)) := by
  apply bounded_prim (P := fun x i => ∀ j < n x, Coeff.equal (p x) (entry (A x) i j)
    (entry (B x) i j)) hn
  change PrimrecPred (fun z : α × ℕ => ∀ j < n z.1, Coeff.equal (p z.1)
    (entry (A z.1) z.2 j) (entry (B z.1) z.2 j))
  apply bounded_prim (hn.comp fst)
  exact equal (hp.comp (fst.comp fst))
    (entry_prim (ha.comp (fst.comp fst)) (snd.comp fst) snd)
    (entry_prim (hb.comp (fst.comp fst)) (snd.comp fst) snd)

end RankUniversal.Calendar.Variable
