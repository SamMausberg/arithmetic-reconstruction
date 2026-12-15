import Arithmetic.Rank.Pairs.RankTwistRaw

/-! The fixed table and the entire binary-triple transformation are primitive recursive. -/
noncomputable section
namespace RankStar.Raw
open RankHom RankUniversal.Graphs Primrec
set_option synthInstance.maxSize 4096

theorem labels_primitive : Primrec labels := PR.product (const tags) list_range

theorem bit_prim {E : Type} [Primcodable E] {S : E → Support} {i : E → Fin 2} {p q : E → Label}
    (hs : Primrec S) (hi : Primrec i) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun e => bit (S e) (i e) (p e) (q e) := by
  have hx := snd.comp hp
  have hy := snd.comp hq
  have hv (j : ℕ) := (PR.member ((const j).pair (hx.pair hy)) hs).decide
  exact (dom_finite test).comp (hi.pair ((fst.comp hp).pair ((fst.comp hq).pair
    ((Primrec.eq.comp hx hy).decide.pair ((hv 0).pair ((hv 1).pair (hv 2)))))))

theorem render_primitive {E : Type} [Primcodable E] {S : E → Support} {n : E → ℕ}
    (hn : Primrec n) (hs : Primrec S) : Primrec fun e => render (n e) (S e) := by
  have hg := labels_primitive.comp hn
  have hp : Primrec₂ (fun d (p : Fin 2 × Label × Label) =>
      bit (S d) p.1 p.2.1 p.2.2) :=
    Primrec₂.mk (bit_prim (hs.comp fst) (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd)))
  have hw := PR.filter (PR.product (const (List.finRange 2)) (PR.product hg hg)) hp
  have hv : Primrec (@Fin.val 2) := dom_finite _
  exact list_map hw (Primrec₂.mk ((hv.comp (fst.comp snd)).pair
    ((Render.atPos_prim (hg.comp fst) (fst.comp (snd.comp snd))).pair
      (Render.atPos_prim (hg.comp fst) (snd.comp (snd.comp snd))))))

theorem compile_primitive : Primrec compile :=
  (list_length.comp (labels_primitive.comp fst)).pair
    ((render_primitive fst (fst.comp snd)).pair (render_primitive fst (snd.comp snd)))

end RankStar.Raw
