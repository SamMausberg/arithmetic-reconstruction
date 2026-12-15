import Arithmetic.Rank.Fields.RankIneqLoops

/-! Primitive-recursive rendering of the signed modular representation. -/
namespace RankIneq.Display
open RankUniversal RankUniversal.Graphs RankHom RankHom.Render RankLoop Primrec Triples
abbrev Sector := ℕ × Label

def tower (n : ℕ) : List Sector :=
  (labels n).map (0,·) ++ ((labels n).map (1,·) ++ (labels n).map (2,·))

def towerNames (n : ℕ) :
    Names (RankMod.Triple (Slots (Fin n) (Fin n))) Sector (tower n) :=
  ⟨_,((names n).covers.map (0,·)).append (((names n).covers.map (1,·)).append
    ((names n).covers.map (2,·))),by
    rintro (x|x|x) (y|y|y) <;> simp [(names n).inj.eq_iff]⟩

theorem tower_prim : Primrec tower :=
  list_append.comp (list_map labels_prim (Primrec₂.mk ((const 0).pair snd)))
    (list_append.comp (list_map labels_prim (Primrec₂.mk ((const 1).pair snd)))
      (list_map labels_prim (Primrec₂.mk ((const 2).pair snd))))

def plusBit : Bit Sector := fun L t a b =>
  if t = 0 then decide (((a.1=0 ∧ b.1=2) ∨ a.1=b.1+1) ∧ a.2=b.2)
  else if a.1 = 0 then
    if b.1 = 1 then positive L 1 a.2 b.2 else
    if b.1 = 2 then decide (a.2=b.2 ∨ positive L 0 a.2 b.2 = true) else false
  else decide (a=b)

def minusBit : Bit Sector := fun _ t a b => decide (t=1 ∧ a.1=0 ∧ a=b)

theorem plus_prim : Prints plusBit := by
  intro E _ L t a b hL ht ha hb
  have hx := fst.comp ha
  have hy := fst.comp hb
  have h0 := Primrec.eq.comp hx (const 0)
  have h1 := Primrec.eq.comp (snd.comp ha) (snd.comp hb)
  have h2 := Primrec.eq.comp hy (const 2)
  have h3 := Primrec.eq.comp hx (nat_add.comp hy (const 1))
  have h4 (k : ℕ) := positive_prim hL (const k) (snd.comp ha) (snd.comp hb)
  exact Primrec.ite (Primrec.eq.comp ht (const 0))
    ((((h0.and h2).or h3).and h1).decide)
    (Primrec.ite h0 (Primrec.ite (Primrec.eq.comp hy (const 1)) (h4 1)
      (Primrec.ite h2 (h1.or (Primrec.eq.comp (h4 0) (const true))).decide (const false)))
      (Primrec.eq.comp ha hb).decide)

theorem minus_prim : Prints minusBit := by
  intro E _ _ t a b _ ht ha hb
  exact ((Primrec.eq.comp ht (const 1)).and
    ((Primrec.eq.comp (fst.comp ha) (const 0)).and (Primrec.eq.comp ha hb))).decide

def group (s : Code) : Signed := render tower plusBit minusBit s

theorem group_prim : Primrec group :=
  render_prim tower_prim plus_prim minus_prim

theorem shift_bit (K : Type) [Field K] (n : ℕ) (L : Support)
    (i j : Slots (Fin n) (Fin n)) :
    (if i=j ∨ positive L 0 ((names n).f i) ((names n).f j) = true then (1:K) else 0) =
      (1+embed (RankHom.cast K (decode n L)) 0) i j := by
  by_cases h : i=j
  · subst j
    simp [RankLoop.shift]
  · simpa [Matrix.add_apply,Matrix.one_apply,h] using show_bit K n L 0 i j

theorem read_bit (K : Type) [Field K] (n : ℕ) (L : Support)
    (i j : Slots (Fin n) (Fin n)) :
    (if positive L 1 ((names n).f i) ((names n).f j) then (1:K) else 0) =
      embed (RankHom.cast K (decode n L)) 1 i j := show_bit K n L 1 i j

set_option maxHeartbeats 1000000 in
theorem group_bit (K : Type) [Field K] (n : ℕ) (L : Support) (t : Fin 2)
    (i j : RankMod.Triple (Slots (Fin n) (Fin n))) :
    (if plusBit L t.val ((towerNames n).f i) ((towerNames n).f j) then (1:K) else 0) -
      (if minusBit L t.val ((towerNames n).f i) ((towerNames n).f j) then 1 else 0) =
      RankMod.encode (embed (RankHom.cast K (decode n L))) t i j := by
  rcases show t=0 ∨ t=1 by omega with rfl|rfl
  · rcases i with a|a|a <;> rcases j with b|b|b <;>
      simp [plusBit,minusBit,towerNames,(names n).inj.eq_iff,RankMod.cycle,RankMod.box,
        RankMod.line,RankMod.col,Matrix.one_apply]
  · rcases i with a|a|a <;> rcases j with b|b|b <;>
      simp [plusBit,minusBit,towerNames,(names n).inj.eq_iff,RankMod.flip,RankMod.box,
        RankMod.line,RankMod.col,Matrix.one_apply,read_bit,shift_bit]

theorem group_read (K : Type) [Field K] (n : ℕ) (L : Support) :
    Pairs.read K (tower n).dedup.length
      (list (tower n) plusBit L,list (tower n) minusBit L) =
      relabel (towerNames n).equiv (RankMod.encode (embed (RankHom.cast K (decode n L)))) :=
  rendered K (towerNames n) _ _ _ _ (group_bit K n L)

theorem group_order (K : Type) [Field K] (s : Code) :
    Pairs.Ordered K (group s) ↔ RankHom.Dominates K s := by
  simp only [Pairs.Ordered,group,render,group_read,relabel_order]
  rw [RankMod.order _ _ (RankMod.unit_embed _) (RankMod.unit_embed _),RankLoop.order]
  rfl

end RankIneq.Display
