import Arithmetic.Rank.Circuits.GateMark

/-!
# The two families of hub and key axes

Both sides use the same names before a final tag separates them.
-/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder

namespace Encoder
abbrev Rail := ℕ × Register

def center (x : Lamp) : Rail :=
  (Nat.pair 0 x.1,x.1,hub)

def key (p : Lamp × Bool × Option ℕ) : Rail :=
  (Nat.pair 1 (Nat.pair p.1.1 (Encodable.encode p.2)),p.1.1,term p.2.1 p.2.2)

def rails (C : GateData) : List Rail :=
  (lamps C).map center ++ ((lamps C) ×ˢ ([false,true] ×ˢ (none :: C.1.map some))).map key

section
open Primrec

theorem center_prim : Primrec center :=
  pair (Primrec₂.natPair.comp (const 0) fst) (pair fst (const hub))

theorem key_prim : Primrec key :=
  pair (Primrec₂.natPair.comp (const 1)
      (Primrec₂.natPair.comp (fst.comp fst) (Primrec.encode.comp snd)))
    (pair (fst.comp fst) (term_prim.comp (fst.comp snd) (snd.comp snd)))

theorem rails_prim : Primrec rails :=
  list_append.comp (PR.map lamps_prim center_prim) (PR.map
    (PR.product lamps_prim (PR.product (const [false,true])
      (list_cons.comp (const none) (PR.map fst option_some)))) key_prim)

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

abbrev Port (Γ E σ : Type*) := Layout.Side (Layout.Label Γ E σ) Γ

def rail : Port Γ E σ → Rail :=
  Sum.elim (fun u => center (h.lamp u))
    (fun p => key (h.lamp p.1,p.2.1,p.2.2.map h.varName))

theorem listsRail : Lists (rails C) h.rail :=
  (h.listsLamp.map center).append
    ((h.listsLamp.product (Lists.bool.product h.listsVar.option)).map key)

theorem rail_name (i j : Port Γ E σ) : (h.rail i).1 = (h.rail j).1 ↔ i = j := by
  rcases i with x|⟨x,b,z⟩ <;> rcases j with y|⟨y,c,t⟩ <;>
    simp [rail,center,key,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff,
      (Option.map_injective h.var_inj).eq_iff,h.lamp_name]

theorem rail_mark (x : Layout.Label Γ E σ) (i : Port Γ E σ) :
    Encoder.read (h.lamp x) (h.rail i).2 = h.mark (Layout.side x i) := by
  classical
  rcases i with u|⟨u,b,z⟩ <;> by_cases hu : u = x <;>
    simp [rail,center,key,Encoder.read,Layout.side,h.lamp_name,hu,mark]

end Encodes
end RankUniversal.Graphs
