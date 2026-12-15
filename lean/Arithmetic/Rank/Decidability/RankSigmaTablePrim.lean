import Arithmetic.Rank.Decidability.RankSigmaTables

/-!
Primitive recursiveness of the matrix operations and equality tests.
-/
namespace RankUniversal.Table
open Primrec Coeff

variable {α : Type*} [Primcodable α] {n r i j : α → ℕ} {A B : α → Table} (p : ℕ)

theorem entry_prim (ha : Primrec A) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => entry (A x) (i x) (j x)) :=
  (list_getD (num 0)).comp ((list_getD []).comp ha hi) hj

theorem tab_prim {f : α → ℕ → ℕ → Scalar} (hn : Primrec n)
    (hf : Primrec (fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2 z.2)) :
    Primrec (fun x => tab (n x) (n x) (f x)) :=
  seq_prim hn (Primrec₂.mk (seq_prim (hn.comp fst) (Primrec₂.mk hf)))

theorem sum_prim {f : α → ℕ → Scalar} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => sum p (n x) (f x)) :=
  nat_rec' (h := fun x s => add p s.2 (f x s.1)) hn (const (num 0)) (Primrec₂.mk ((add_prim p).comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))))

theorem nat_prim (hn : Primrec n) (hi : Primrec i) :
    Primrec (fun x => nat (n x) (i x)) :=
  tab_prim (f := fun x a b => num (if a = b then i x else 0)) hn
    (num_prim.comp (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd)
      (hi.comp (fst.comp fst)) (const 0)))

theorem minus_prim (hn : Primrec n) (ha : Primrec A) :
    Primrec (fun x => minus (n x) (A x)) :=
  tab_prim (f := fun x i j => opp (entry (A x) i j)) hn
    (opp_prim.comp (entry_prim (ha.comp (fst.comp fst)) (snd.comp fst) snd))

theorem plus_prim (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) :
    Primrec (fun x => plus p (n x) (A x) (B x)) :=
  tab_prim (f := fun x i j => add p (entry (A x) i j) (entry (B x) i j)) hn
    ((add_prim p).comp (entry_prim (ha.comp (fst.comp fst)) (snd.comp fst) snd)
      (entry_prim (hb.comp (fst.comp fst)) (snd.comp fst) snd))

theorem product_prim (hn : Primrec n) (hr : Primrec r) (ha : Primrec A) (hb : Primrec B) :
    Primrec (fun x => product p (n x) (r x) (A x) (B x)) := by
  apply tab_prim (f := fun x i j => sum p (r x)
    (fun l => mul p (entry (A x) i l) (entry (B x) l j))) hn
  apply sum_prim p (hr.comp (fst.comp fst))
  apply Primrec₂.mk
  exact (mul_prim p).comp
    (entry_prim (ha.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (entry_prim (hb.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))

theorem same_prim (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) :
    PrimrecPred (fun x => same p (n x) (A x) (B x)) := by
  apply bounded_prim (P := fun x i => ∀ j < n x, equal p (entry (A x) i j)
    (entry (B x) i j)) hn
  change PrimrecPred (fun z : α × ℕ => ∀ j < n z.1, equal p
    (entry (A z.1) z.2 j) (entry (B z.1) z.2 j))
  apply bounded_prim (hn.comp fst)
  exact (equal_prim p).comp (entry_prim (ha.comp (fst.comp fst)) (snd.comp fst) snd)
    (entry_prim (hb.comp (fst.comp fst)) (snd.comp fst) snd)

end RankUniversal.Table
