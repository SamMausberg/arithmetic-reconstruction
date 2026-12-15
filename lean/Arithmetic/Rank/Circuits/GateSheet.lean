import Arithmetic.Rank.Circuits.GateBasis
import Arithmetic.Rank.Circuits.GatePrim

/-! Names and materialized equations for the two copies of the label set. -/

namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder

namespace Encoder

/-- Name, variable flag, output flag, and list of terms. -/
abbrev Lamp := ℕ × Bool × Bool × List GateTerm

def variableLamp (n : ℕ) : Lamp :=
  (Nat.pair 0 n,true,false,[(false,some n,none),(true,none,some n)])

def equationLamp (q : ℕ × List GateTerm) : Lamp :=
  (Nat.pair 1 q.1,false,false,q.2)

def outputLamp (p : ℕ × ℕ) : Lamp :=
  (Nat.pair 2 p.1,false,true,[])

def lamps (C : GateData) : List Lamp :=
  C.1.map variableLamp ++ (C.2.2.1.map equationLamp ++ C.2.1.map outputLamp)

def sheet (x y : Lamp) : List GateTerm :=
  if x.2.1 then x.2.2.2 else if y.2.1 then y.2.2.2 else x.2.2.2

def tested (x y : Lamp) : Bool :=
  decide (¬(x.2.2.1 = true ∧ x.1 = y.1))

section
open Primrec

theorem variableLamp_prim : Primrec variableLamp :=
  pair (Primrec₂.natPair.comp (const 0) .id) (pair (const true) (pair (const false)
    (list_cons.comp (pair (const false) (pair option_some (const none)))
      (PR.singleton (pair (const true) (pair (const none) option_some))))))

theorem equationLamp_prim : Primrec equationLamp :=
  pair (Primrec₂.natPair.comp (const 1) fst) (pair (const false) (pair (const false) snd))

theorem outputLamp_prim : Primrec outputLamp :=
  pair (Primrec₂.natPair.comp (const 2) fst) (const (false,true,[]))

theorem lamps_prim : Primrec lamps :=
  list_append.comp (PR.map fst variableLamp_prim) (list_append.comp
    (PR.map (fst.comp (snd.comp snd)) equationLamp_prim)
    (PR.map (fst.comp snd) outputLamp_prim))

theorem sheet_prim : Primrec₂ sheet :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp fst)) (const true))
    (snd.comp (snd.comp (snd.comp fst)))
    (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp snd)) (const true))
      (snd.comp (snd.comp (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp fst)))))

theorem tested_prim : Primrec₂ tested :=
  Primrec₂.mk (((Primrec.eq.comp (fst.comp (snd.comp (snd.comp fst))) (const true)).and
    (Primrec.eq.comp (fst.comp fst) (fst.comp snd))).not.decide)

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

def output (i : σ) : ℕ × ℕ := (h.outName i,h.varName (P.output i))
def equation (e : E) : ℕ × List GateTerm :=
  (h.eqName e,(P.equation e).map (termCode h.varName))

theorem output_inj : Function.Injective h.output :=
  fun _ _ e => h.out_inj (Prod.mk.inj e).1

theorem equation_inj : Function.Injective h.equation :=
  fun _ _ e => h.eq_inj (Prod.mk.inj e).1

theorem listsVar : Lists C.1 h.varName := h.inputs
theorem listsOut : Lists C.2.1 h.output := h.outputs
theorem listsEq : Lists C.2.2.1 h.equation := h.equations

def lamp : Layout.Label Γ E σ → Lamp :=
  Sum.elim (fun g => variableLamp (h.varName g))
    (Sum.elim (fun e => equationLamp (h.equation e)) (fun i => outputLamp (h.output i)))

theorem listsLamp : Lists (lamps C) h.lamp :=
  (h.listsVar.map variableLamp).append
    ((h.listsEq.map equationLamp).append (h.listsOut.map outputLamp))

theorem lamp_name (u v : Layout.Label Γ E σ) : (h.lamp u).1 = (h.lamp v).1 ↔ u = v := by
  rcases u with g|e|i <;> rcases v with f|a|j <;>
    simp [lamp,variableLamp,equationLamp,outputLamp,equation,output,Nat.pair_eq_pair,
      h.var_inj.eq_iff,h.eq_inj.eq_iff,h.out_inj.eq_iff]

theorem lamp_output (u : Layout.Label Γ E σ) :
    (h.lamp u).2.2.1 = true ↔ u ∈ Set.range (@Layout.showAt Γ E σ) := by
  rcases u with g|e|i <;>
    simp [lamp,variableLamp,equationLamp,outputLamp,Set.mem_range,Layout.showAt]

theorem sheet_eq (u v : Layout.Label Γ E σ) :
    sheet (h.lamp u) (h.lamp v) = (Layout.sheet P u v).map (termCode h.varName) := by
  rcases u with g|e|i <;> rcases v with f|a|j <;> rfl

theorem tested_eq (u v : Layout.Label Γ E σ) :
    tested (h.lamp u) (h.lamp v) = true ↔ Layout.tested u v := by
  rw [tested,decide_eq_true_eq,h.lamp_output,h.lamp_name]
  constructor
  · intro hne i hi hj
    exact hne ⟨⟨i,hi.symm⟩,hi.trans hj.symm⟩
  · rintro ht ⟨⟨i,rfl⟩,rfl⟩
    exact ht i rfl rfl

end Encodes
end RankUniversal.Graphs
