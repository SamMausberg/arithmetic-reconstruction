import Arithmetic.Rank.Fields.RankIneqPairs
import Arithmetic.Rank.Comparisons.RankModSigned

/-! Primitive-recursive rendering of two signed pairs by support lists. -/
namespace RankIneq.Display
open RankUniversal RankUniversal.Graphs RankHom RankHom.Render RankLoop Primrec Triples
variable {A D : Type} [DecidableEq A]

abbrev Bit (A : Type) := Support → ℕ → A → A → Bool

def list (l : List A) (F : Bit A) (L : Support) : Support :=
  let g := l.dedup
  ((List.range 2 ×ˢ (g ×ˢ g)).filter (fun p => F L p.1 p.2.1 p.2.2)).map
    (fun p => (p.1,atPos g p.2.1,atPos g p.2.2))

def render (l : ℕ → List A) (F G : Bit A) (s : Code) : Signed :=
  ((l s.1).dedup.length,(list (l s.1) F s.2.1,list (l s.1) G s.2.1),
    (list (l s.1) F s.2.2,list (l s.1) G s.2.2))

theorem listed (l : List A) (F : Bit A) (L : Support) {t : Fin 2} {p q : A}
    (hp : p ∈ l.dedup) (hq : q ∈ l.dedup) :
    (t.val,atPos l.dedup p,atPos l.dedup q) ∈ list l F L ↔ F L t.val p q = true := by
  rw [list,List.mem_map]
  constructor
  · rintro ⟨⟨u,a,b⟩,h,he⟩
    obtain ⟨hm,hb⟩ := List.mem_filter.mp h
    obtain ⟨_,hab⟩ := List.mem_product.mp hm
    obtain ⟨ha,hb'⟩ := List.mem_product.mp hab
    obtain ⟨hu,hrest⟩ := Prod.mk.inj he
    have ea : a = p := (List.idxOf_inj ha hp).mp (Prod.mk.inj hrest).1
    have eb : b = q := (List.idxOf_inj hb' hq).mp (Prod.mk.inj hrest).2
    change u = t.val at hu
    subst a b u
    exact hb
  · intro h
    exact ⟨(t.val,p,q),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_range.mpr t.isLt,List.mem_product.mpr ⟨hp,hq⟩⟩,h⟩,rfl⟩

theorem rendered (K : Type) [Field K] {l : List A} (a : Names D A l)
    (F G : Bit A) (L : Support) (B : Pair D K)
    (h : ∀ t i j, (if F L t.val (a.f i) (a.f j) then (1:K) else 0) -
      (if G L t.val (a.f i) (a.f j) then 1 else 0) = B t i j) :
    Pairs.read K l.dedup.length (list l F L,list l G L) = relabel a.equiv B := by
  funext t
  ext x y
  obtain ⟨i,rfl⟩ := a.equiv.surjective x
  obtain ⟨j,rfl⟩ := a.equiv.surjective y
  have he (T : Bit A) : ((t.val,(a.equiv i).val,(a.equiv j).val) ∈ list l T L) ↔
      T L t.val (a.f i) (a.f j) = true :=
    listed l T L (t := t) (a.covers.dedup.mem i) (a.covers.dedup.mem j)
  simp [Pairs.read,sign,he,relabel,h]

def Prints [Primcodable A] (F : Bit A) :=
  ∀ {E : Type} [Primcodable E] {L : E → Support} {t : E → ℕ} {p q : E → A},
    Primrec L → Primrec t → Primrec p → Primrec q →
    Primrec (fun x => F (L x) (t x) (p x) (q x))

variable [Primcodable A] {F G : Bit A}

theorem list_prim {E : Type} [Primcodable E] {l : E → List A} {L : E → Support}
    (hl : Primrec l) (hF : Prints F) (hL : Primrec L) :
    Primrec (fun e => list (l e) F (L e)) := by
  have hg := PR.dedup.comp hl
  have hp : Primrec₂ (fun e (p : ℕ × A × A) =>
      F (L e) p.1 p.2.1 p.2.2) :=
    Primrec₂.mk (hF (hL.comp fst) (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd)))
  have hw := PR.filter (PR.product (const (List.range 2)) (PR.product hg hg)) hp
  exact list_map hw (Primrec₂.mk ((fst.comp snd).pair
    ((atPos_prim (hg.comp fst) (fst.comp (snd.comp snd))).pair
      (atPos_prim (hg.comp fst) (snd.comp (snd.comp snd))))))

theorem render_prim {l : ℕ → List A} (hl : Primrec l) (hF : Prints F) (hG : Prints G) :
    Primrec (render l F G) :=
  (list_length.comp (PR.dedup.comp (hl.comp fst))).pair
    (((list_prim (hl.comp fst) hF (fst.comp snd)).pair
      (list_prim (hl.comp fst) hG (fst.comp snd))).pair
    ((list_prim (hl.comp fst) hF (snd.comp snd)).pair
      (list_prim (hl.comp fst) hG (snd.comp snd))))

end RankIneq.Display
