import Arithmetic.Rank.Fields.RankIneqRender

/-! Effective rendering of the binary two-loop embedding. -/
namespace RankIneq.Display
open RankUniversal RankUniversal.Graphs RankHom RankHom.Render RankLoop Primrec Triples

abbrev Label := ℕ × Bool × ℕ

def labels (n : ℕ) : List Label :=
  List.range 5 ×ˢ (((List.range n).map fun i => (false,i)) ++
    ((List.range n).map fun i => (true,i)))

def names (n : ℕ) : Names (Slots (Fin n) (Fin n)) Label (labels n) :=
  ⟨_,(Lists.range 5).product (((Lists.range n).map (fun i => (false,i))).append
    ((Lists.range n).map (fun i => (true,i)))),by
    rintro ⟨a,i|i⟩ ⟨b,j|j⟩ <;> simp [Fin.val_inj]⟩

theorem labels_prim : Primrec labels :=
  PR.product (const (List.range 5))
    (list_append.comp (list_map list_range (Primrec₂.mk ((const false).pair snd)))
      (list_map list_range (Primrec₂.mk ((const true).pair snd))))

def positive : Bit Label := fun L t a b =>
  if t = 0 then decide (a.1+1=b.1 ∧ a.2=b.2)
  else if b.1 = 0 then decide (a.1=4 ∧ a.2=b.2)
  else if b.1 = 1 then decide (a.1=0 ∧ a.2=b.2 ∧ b.2.1=false)
  else decide (a.1=0 ∧ a.2.1=true ∧ b.2.1=false ∧ (b.1-2,a.2.2,b.2.2) ∈ L)

def negative : Bit Label := fun _ _ _ _ => false

theorem positive_prim : Prints positive := by
  intro E _ L t a b hL ht ha hb
  have hx := fst.comp ha
  have hy := fst.comp hb
  have h0 := Primrec.eq.comp hx (const 0)
  have h1 := Primrec.eq.comp (snd.comp ha) (snd.comp hb)
  have h2 := Primrec.eq.comp (fst.comp (snd.comp hb)) (const false)
  have h3 := Primrec.eq.comp (fst.comp (snd.comp ha)) (const true)
  have h4 := membership_prim hL ((nat_sub.comp hy (const 2)).pair
    ((snd.comp (snd.comp ha)).pair (snd.comp (snd.comp hb))))
  exact Primrec.ite (Primrec.eq.comp ht (const 0))
    (((Primrec.eq.comp (nat_add.comp hx (const 1)) hy).and h1).decide)
    (Primrec.ite (Primrec.eq.comp hy (const 0))
      (((Primrec.eq.comp hx (const 4)).and h1).decide)
      (Primrec.ite (Primrec.eq.comp hy (const 1)) (h0.and (h1.and h2)).decide
        (h0.and (h3.and (h2.and h4))).decide))

theorem negative_prim : Prints negative :=
  fun _ _ _ _ => const false

def loops (s : Code) : Signed := render labels positive negative s

theorem loops_prim : Primrec loops :=
  render_prim labels_prim positive_prim negative_prim

theorem show_bit (K : Type) [Field K] (n : ℕ) (L : Support)
    (t : Fin 2) (a b : Slots (Fin n) (Fin n)) :
    (if positive L t.val ((names n).f a) ((names n).f b) then (1:K) else 0) =
      embed (RankHom.cast K (decode n L)) t a b := by
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · rcases a with ⟨a,u|v⟩ <;> rcases b with ⟨b,w|y⟩ <;>
      simp [positive,names,RankLoop.shift,Fin.val_inj]
  · have h4 (a : Fin 5) : a.val = 4 ↔ a = 4 := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    rcases b with ⟨b,w⟩
    rcases slots_cases b with rfl|rfl|⟨k,rfl⟩
    · rcases a with ⟨a,u|v⟩ <;> rcases w with w|y <;>
        simp [positive,names,RankLoop.read,Fin.val_inj,h4]
    · rcases a with ⟨a,u|v⟩ <;> rcases w with w|y <;>
        simp [positive,names,RankLoop.read,Fin.val_inj,Fin.val_eq_zero_iff]
    · rcases a with ⟨a,u|v⟩ <;> rcases w with w|y <;>
        simp [positive,names,RankLoop.read,tag,tail,cast_decode,Fin.val_eq_zero_iff,ite_and]

theorem loop_read (K : Type) [Field K] (n : ℕ) (L : Support) :
    Pairs.read K (labels n).dedup.length
      (list (labels n) positive L,list (labels n) negative L) =
      relabel (names n).equiv (embed (RankHom.cast K (decode n L))) := by
  apply rendered
  intro t i j
  simp [negative,show_bit]

theorem loop_order (K : Type) [Field K] (s : Code) :
    Pairs.Ordered K (loops s) ↔ RankHom.Dominates K s := by
  simp only [Pairs.Ordered,loops,render,loop_read,relabel_order,RankLoop.order,
    Dominates,RankHom.first,RankHom.second]

end RankIneq.Display
