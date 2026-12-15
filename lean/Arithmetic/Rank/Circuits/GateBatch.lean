import Arithmetic.Rank.Circuits.GateBoard

/-! The mutually coupled copies, with a common objective size. -/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder RankGap.Transfer

namespace Encoder

abbrev Ticket := ℕ × Card

def goalView (p : ℕ × ℕ) : Card := (3,p.1,false,variableLamp 0)

def cards (C : GateData) : List Card := localCards C ++ C.2.1.map goalView

def tickets (C : GateData) (k : ℕ) : List Ticket := List.range k ×ˢ cards C

def edge (C : GateData) (p q : Ticket) : Bool :=
  if p.2.1 = 3 then
    if q.2.1 = 3 then decide (p.1 ≠ q.1)
    else decide (p.1 = q.1 ∧ ¬ q.2.2.2.1 = true)
  else if q.2.1 = 3 then decide (p.1 = q.1 ∧ ¬ p.2.2.2.1 = true)
  else decide (p.1 = q.1 ∧ within C p.2 q.2 = true)

section
open Primrec

theorem goalView_prim : Primrec goalView :=
  pair (const 3) (pair fst (const (false,variableLamp 0)))

theorem cards_prim : Primrec cards :=
  list_append.comp localCards_prim (PR.map (fst.comp snd) goalView_prim)

theorem tickets_prim : Primrec₂ tickets :=
  Primrec₂.mk (PR.product (list_range.comp snd) (cards_prim.comp fst))

theorem edge_prim {α : Type*} [Primcodable α] {C : α → GateData} {p q : α → Ticket}
    (hc : Primrec C) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x => edge (C x) (p x) (q x)) := by
  have p3 := Primrec.eq.comp (fst.comp (snd.comp hp)) (const 3)
  have q3 := Primrec.eq.comp (fst.comp (snd.comp hq)) (const 3)
  have same := Primrec.eq.comp (fst.comp hp) (fst.comp hq)
  have pt := Primrec.eq.comp (fst.comp (snd.comp (snd.comp (snd.comp hp)))) (const true)
  have qt := Primrec.eq.comp (fst.comp (snd.comp (snd.comp (snd.comp hq)))) (const true)
  exact Primrec.ite p3 (Primrec.ite q3 same.not.decide (same.and qt.not).decide)
    (Primrec.ite q3 (same.and pt.not).decide
      (same.and (Primrec.eq.comp (within_prim hc (snd.comp hp) (snd.comp hq))
        (const true))).decide)

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

abbrev Batch (P : Gates Γ E σ) (k : ℕ) := Joint (Fin k) (House P) σ

def batchGraph (P : Gates Γ E σ) (k : ℕ) : SimpleGraph (Batch P k) :=
  amplify (Layout.board P).graph (Layout.board P).test σ (Fin k)

def card : House P ⊕ σ → Card :=
  Sum.elim h.localCard (fun i => goalView (h.output i))

def ticket {k : ℕ} (x : Batch P k) : Ticket := (x.1,h.card x.2)

theorem listsTicket (k : ℕ) : Lists (tickets C k) (@ticket Γ E σ C P h k) :=
  (Lists.range k).product (h.listsLocal.append (h.listsOut.map goalView))

theorem card_inj : Function.Injective h.card := by
  rintro (z|i) (w|j) e
  · exact congrArg Sum.inl (h.local_inj e)
  · exact False.elim (h.local_flag z (congrArg Prod.fst e))
  · exact False.elim (h.local_flag w (congrArg Prod.fst e.symm))
  · exact congrArg Sum.inr (h.out_inj (congrArg (fun a : Card => a.2.1) e))

theorem ticket_inj (k : ℕ) : Function.Injective (@ticket Γ E σ C P h k) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (h.card_inj (Prod.mk.inj e).2)

theorem local_not (u : House P) :
    (h.localCard u).2.2.1 = false ↔ ¬ (Layout.board P).test u := by
  rw [← h.local_test]
  simp

theorem ticket_edge {k : ℕ} (x y : Batch P k) :
    edge C (h.ticket x) (h.ticket y) = true ↔ (batchGraph P k).Adj x y := by
  change _ ↔ jointAdj (Layout.board P).graph (Layout.board P).test x y
  rcases x with ⟨i,u|a⟩ <;> rcases y with ⟨j,v|b⟩ <;>
    simp [ticket,card,goalView,edge,h.local_flag,h.local_edge,h.local_not,jointAdj,Fin.ext_iff]

end Encodes
end RankUniversal.Graphs
