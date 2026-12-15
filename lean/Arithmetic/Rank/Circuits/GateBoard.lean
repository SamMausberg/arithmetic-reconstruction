import Arithmetic.Rank.Circuits.GateScheme

/-! The private graph in each copy of the amplifier. -/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder RankGap.Transfer

namespace Encoder

/-- Category, identifier, incidence with the objective, and label data. -/
abbrev Card := ℕ × ℕ × Bool × Lamp
scoped instance instTermDec : DecidableEq GateTerm := inferInstance
scoped instance instLampDec : DecidableEq Lamp := inferInstance

def frame (C : GateData) (n : ℕ) : Card :=
  (0,n,decide (n ∈ watch C),variableLamp 0)

def rowView (x : Lamp) : Card := (1,x.1,x.2.2.1,x)
def colView (x : Lamp) : Card := (2,x.1,x.2.2.1,x)

def localCards (C : GateData) : List Card :=
  (nodes (names C)).map (frame C) ++
    ((lamps C).map rowView ++ (lamps C).map colView)

def directed (C : GateData) (a b : Card) : Bool :=
  if a.1 = 0 then
    if b.1 = 0 then decide ((a.2.1,b.2.1) ∈ rigPairs (names C))
    else if b.1 = 1 then decide (a.2.1 ∈ pins C false b.2.2.2)
    else decide (a.2.1 ∈ pins C true b.2.2.2)
  else if a.1 = 1 ∧ b.1 = 2 then tested a.2.2.2 b.2.2.2
  else false

def within (C : GateData) (a b : Card) : Bool :=
  decide (a ≠ b ∧ ¬ directed C a b = true ∧ ¬ directed C b a = true)

section
open Primrec

theorem frame_prim : Primrec₂ frame := Primrec₂.mk
  (pair (const 0) (pair snd (pair (PR.member snd (watch_prim.comp fst)).decide (const _))))

theorem rowView_prim : Primrec rowView :=
  pair (const 1) (pair fst (pair (fst.comp (snd.comp snd)) .id))

theorem colView_prim : Primrec colView :=
  pair (const 2) (pair fst (pair (fst.comp (snd.comp snd)) .id))

theorem localCards_prim : Primrec localCards :=
  list_append.comp (list_map (nodes_prim.comp names_prim) frame_prim)
    (list_append.comp (PR.map lamps_prim rowView_prim) (PR.map lamps_prim colView_prim))

variable {α : Type*} [Primcodable α] {C : α → GateData} {a b : α → Card}

theorem directed_prim (hc : Primrec C) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => directed (C x) (a x) (b x)) := by
  have A := fst.comp (snd.comp ha)
  have B := fst.comp (snd.comp hb)
  have D := snd.comp (snd.comp (snd.comp hb))
  exact Primrec.ite (Primrec.eq.comp (fst.comp ha) (const 0))
    (Primrec.ite (Primrec.eq.comp (fst.comp hb) (const 0))
      (PR.member (pair A B) (rigPairs_prim.comp (names_prim.comp hc))).decide
      (Primrec.ite (Primrec.eq.comp (fst.comp hb) (const 1))
        (PR.member A ((pins_prim false).comp hc D)).decide
        (PR.member A ((pins_prim true).comp hc D)).decide))
    (Primrec.ite ((Primrec.eq.comp (fst.comp ha) (const 1)).and
      (Primrec.eq.comp (fst.comp hb) (const 2)))
      (tested_prim.comp (snd.comp (snd.comp (snd.comp ha))) D) (const false))

theorem within_prim (hc : Primrec C) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => within (C x) (a x) (b x)) :=
  ((Primrec.eq.comp ha hb).not.and
    ((Primrec.eq.comp (directed_prim hc ha hb) (const true)).not.and
      (Primrec.eq.comp (directed_prim hc hb ha) (const true)).not)).decide

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

abbrev House (P : Gates Γ E σ) :=
  Private (Layout.Axis P) (Layout.Label Γ E σ) (Layout.Label Γ E σ)

def localCard : House P → Card :=
  Sum.elim (fun z => frame C (node h.name z))
    (Sum.elim (fun x => rowView (h.lamp x)) (fun x => colView (h.lamp x)))

theorem listsLocal : Lists (localCards C) h.localCard :=
  ((listsNodes h.name h.listsNames).map (frame C)).append
    ((h.listsLamp.map rowView).append (h.listsLamp.map colView))

theorem local_inj : Function.Injective h.localCard := by
  intro x y he
  have he' := congrArg (fun a : Card => (a.1,a.2.1)) he
  rcases x with x|u|v <;> rcases y with y|s|t <;>
    simp [localCard,frame,rowView,colView,h.lamp_name,(node_inj h.name h.name_inj).eq_iff] at he' ⊢
  all_goals exact he'

theorem local_test (x : House P) :
    (h.localCard x).2.2.1 = true ↔ (Layout.board P).test x := by
  rcases x with x|u|v
  · exact (Iff.of_eq decide_eq_true_eq).trans (h.watch_iff x)
  · exact h.lamp_output u
  · exact h.lamp_output v

theorem local_flag (x : House P) : (h.localCard x).1 ≠ 3 := by
  rcases x with x|u|v <;> simp [localCard,frame,rowView,colView]

theorem local_edge (x y : House P) :
    within C (h.localCard x) (h.localCard y) = true ↔ (Layout.board P).graph.Adj x y := by
  rw [within,decide_eq_true_eq,ne_eq,h.local_inj.eq_iff]
  change _ ↔ (Layout.board P).Adj x y
  rcases x with x|u|v <;> rcases y with y|s|t <;>
    simp [Board.Adj,localCard,frame,rowView,colView,directed,rigGraph,
      rig_ban h.listsNames h.name_inj,h.row_pin,h.col_pin,h.tested_eq]
  all_goals rfl

end Encodes
end RankUniversal.Graphs
