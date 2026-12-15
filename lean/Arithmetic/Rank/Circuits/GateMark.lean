import Arithmetic.Rank.Circuits.GateSheet

/-! Finite tests on marked coordinates. -/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder

namespace Encoder

abbrev Sign := ℕ × Bool × Option ℕ
abbrev Register := ℕ × Sign

def empty : Sign := (0,false,none)
def hub : Sign := (1,false,none)
def term (b : Bool) (v : Option ℕ) : Sign := (2,b,v)

def isLinked (x y : Sign) : Bool :=
  decide (x.1 = 2 ∧
    (y = term (!x.2.1) x.2.2 ∨ (x = term true none ∧ y = hub)))

def blank : Register := (0,empty)

def read (x : Lamp) (r : Register) : Sign :=
  if r.1 = x.1 then r.2 else empty

section
open Primrec

theorem term_prim : Primrec₂ term := Primrec₂.mk (pair (const 2) (pair fst snd))

theorem linked_prim : Primrec₂ isLinked := by
  apply Primrec₂.mk
  have hp : Primrec fun z : Sign × Sign => term (!z.1.2.1) z.1.2.2 :=
    term_prim.comp ((dom_bool Bool.not).comp (fst.comp (snd.comp fst))) (snd.comp (snd.comp fst))
  exact ((Primrec.eq.comp (fst.comp fst) (const 2)).and ((Primrec.eq.comp snd hp).or
    ((Primrec.eq.comp fst (const (term true none))).and (Primrec.eq.comp snd (const hub))))).decide

theorem read_prim : Primrec₂ read := Primrec₂.mk
  (Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst)) (snd.comp snd) (const empty))

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

def mark : Mark Γ → Sign
  | .empty => empty
  | .base => hub
  | .term b z => term b (z.map h.varName)

theorem mark_empty (a : Mark Γ) : h.mark a = empty ↔ a = .empty := by
  cases a <;> simp [mark,empty,hub,term]

theorem link_iff (a b : Mark Γ) :
    Mark.Link a b ↔ (∃ s i, a = .term s i ∧ b = .term (!s) i) ∨
      (a = .term true none ∧ b = .base) := by
  constructor
  · intro hl
    cases hl with
    | pair s i => exact .inl ⟨s,i,rfl,rfl⟩
    | pin => exact .inr ⟨rfl,rfl⟩
  · rintro (⟨s,i,rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .pair s i
    · exact .pin

theorem mark_link (a b : Mark Γ) :
    isLinked (h.mark a) (h.mark b) = true ↔ Mark.Link a b := by
  rw [link_iff]
  cases a <;> cases b <;>
    simp [isLinked,mark,empty,hub,term,(Option.map_injective h.var_inj).eq_iff]
  rename_i s i t j
  cases s <;> cases t <;> simp [eq_comm]

theorem read_blank (x : Lamp) : read x blank = empty := by
  simp [Encoder.read,blank]

theorem read_mark (x u : Layout.Label Γ E σ) (t : Mark Γ) [Decidable (u = x)] :
    read (h.lamp x) ((h.lamp u).1,h.mark t) = h.mark (if u = x then t else .empty) := by
  simp only [Encoder.read,h.lamp_name]
  split <;> rfl

end Encodes
end RankUniversal.Graphs
