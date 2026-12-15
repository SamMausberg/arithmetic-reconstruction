import Arithmetic.Rank.Comparisons.RankHomPrim

/-! The renderer of binary triples is primitive recursive. -/
namespace RankHom.Render
open Primrec RankUniversal.Graphs RankLinear
variable {A B D E : Type} [Primcodable A] [Primcodable B] [Primcodable D] [Primcodable E]
  [DecidableEq A] [DecidableEq B]
  {l : D → List A} {r : D → List B} {S T : D → Selector A B}

theorem atPos_prim {x : E → A} {z : E → List A} (hz : Primrec z) (hx : Primrec x) :
    Primrec (fun e => atPos (z e) (x e)) :=
  list_idxOf.comp hx hz

theorem grid_prim (hl : Primrec l) (hr : Primrec r) :
    Primrec (fun d => grid (l d) (r d)) :=
  PR.dedup.comp (PR.product hr (PR.product hl hl))

theorem bit_prim (hl : Primrec l) (hs : PrimPick S) {x : E → D} {t : E → ℕ}
    {p q : E → Label A B} (hx : Primrec x) (ht : Primrec t) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun e => bit (l (x e)) (S (x e)) (t e) (p e) (q e)) := by
  have ha : Primrec (fun e => alphabet (l (x e))) :=
    PR.dedup.comp (PR.product (hl.comp hx) (hl.comp hx))
  have hi := atPos_prim ha (snd.comp hp)
  have hj := atPos_prim ha (snd.comp hq)
  have hu := (Primrec.eq.comp (fst.comp hp) (fst.comp hq)).and
    (Primrec.eq.comp hi (nat_add.comp hj (const 1)))
  have hv := (Primrec.eq.comp hp hq).and (Primrec.eq.comp hi (const 0)).not
  have hw := (Primrec.eq.comp hi (const 0)).and
    (Primrec.eq.comp (hs hx (fst.comp hp) (fst.comp hq)) (option_some.comp (snd.comp hq)))
  exact Primrec.ite (Primrec.eq.comp ht (const 0)) hu.decide
    (Primrec.ite (Primrec.eq.comp ht (const 1)) hv.decide hw.decide)

theorem print_prim (hl : Primrec l) (hr : Primrec r) (hs : PrimPick S) :
    Primrec (fun d => print (l d) (r d) (S d)) := by
  have hg := grid_prim hl hr
  have hp : Primrec₂ (fun d (p : ℕ × Label A B × Label A B) =>
      bit (l d) (S d) p.1 p.2.1 p.2.2) :=
    Primrec₂.mk (bit_prim hl hs fst (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd)))
  have hw := PR.filter (PR.product (const (List.range 3)) (PR.product hg hg)) hp
  exact list_map hw (Primrec₂.mk ((fst.comp snd).pair
    ((atPos_prim (hg.comp fst) (fst.comp (snd.comp snd))).pair
      (atPos_prim (hg.comp fst) (snd.comp (snd.comp snd))))))

theorem code_prim (hl : Primrec l) (hr : Primrec r) (hs : PrimPick S) (ht : PrimPick T) :
    Primrec (fun d => code (l d) (r d) (S d) (T d)) :=
  (list_length.comp (grid_prim hl hr)).pair
    ((print_prim hl hr hs).pair (print_prim hl hr ht))

end RankHom.Render
