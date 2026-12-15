import Arithmetic.Rank.Circuits.GateAxes

/-! The coordinate list indexes the precise layout of the signed gate system. -/
namespace RankUniversal.Graphs.Encodes
open NCPoly RankGap.Decoder Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

def atEntry (i : Layout.Entries P) : Coord :=
  entry (h.lamp i.1) (h.lamp i.2.1) i.2.2

def axis : Layout.Axis P → Coord :=
  Sum.elim (Sum.elim
    (Sum.elim (fun i => rowAxis (h.rail i)) (fun i => colAxis (h.rail i)))
    (Sum.elim h.atEntry (fun i => spots (h.output i)))) filler

def name (i : Layout.Axis P) := (h.axis i).1

theorem listsEntries : Lists ((lamps C).flatMap fun x => (lamps C).flatMap (entries x))
    h.atEntry := by
  apply h.listsLamp.flatMap (T := fun u => Σ v, Fin (Layout.sheet P u v).length)
    (v := fun u p => h.atEntry ⟨u,p⟩)
  intro u
  apply h.listsLamp.flatMap (T := fun v => Fin (Layout.sheet P u v).length)
    (v := fun v j => h.atEntry ⟨u,v,j⟩)
  intro v
  rw [entries,h.sheet_eq u v,List.length_map]
  exact (Lists.range _).map _

theorem listsAxes : Lists (axes C) h.axis :=
  (((h.listsRail.map rowAxis).append (h.listsRail.map colAxis)).append
    (h.listsEntries.append (h.listsOut.map spots))).append (Lists.bool.map filler)

theorem listsNames : Lists (names C) h.name := h.listsAxes.map Prod.fst

def entryIndex (i : Layout.Entries P) :=
  Nat.pair (h.lamp i.1).1 (Nat.pair (h.lamp i.2.1).1 i.2.2)

theorem entry_inj : Function.Injective h.entryIndex := by
  rintro ⟨u,v,i⟩ ⟨x,y,j⟩ e
  simp only [entryIndex,Nat.pair_eq_pair,h.lamp_name] at e
  rcases e with ⟨rfl,rfl,e⟩
  rw [Fin.ext e]

theorem entry_name (i : Layout.Entries P) : (h.atEntry i).1 = Nat.pair 2 (h.entryIndex i) :=
  rfl

theorem name_inj : Function.Injective h.name := by
  rintro (((x|x)|(x|x))|x) (((y|y)|(y|y))|y) <;>
    simp [name,axis,rowAxis,colAxis,h.entry_name,spots,output,filler,Nat.pair_eq_pair,
      h.rail_name,h.entry_inj.eq_iff,h.out_inj.eq_iff,Encodable.encode_injective.eq_iff]

theorem axis_spot (i : Layout.Axis P) :
    (h.axis i).2.1 = true ↔ i ∈ Set.range (Layout.board P).spot := by
  rcases i with ((x|x)|(x|x))|x <;>
    simp [axis,rowAxis,colAxis,atEntry,entry,spots,filler,Set.mem_range,Layout.board]

theorem term_get (u v : Layout.Label Γ E σ) (j : Fin (Layout.sheet P u v).length) :
    (sheet (h.lamp u) (h.lamp v)).getD j (false,none,none) =
    termCode h.varName ((Layout.sheet P u v).get j) := by
  rw [h.sheet_eq,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem j.isLt]
  rfl

theorem read_spot (x : Layout.Label Γ E σ) (i : σ) :
    Encoder.read (h.lamp x) ((outputLamp (h.output i)).1,term false (some (h.output i).2)) =
    h.mark (Layout.obsTag P x i) := by
  change Encoder.read (h.lamp x) ((h.lamp (Layout.showAt i)).1,term false (some (h.output i).2))
    = _
  by_cases e : x = Layout.showAt i <;>
    simp [Encoder.read,h.lamp_name,Layout.obsTag,e,Ne.symm,mark,output]

theorem row_tag (x : Layout.Label Γ E σ) (i : Layout.Axis P) :
    tag false (h.lamp x) (h.axis i) = h.mark (((Layout.board P).row x).tag i) := by
  change _ = h.mark (Layout.leftTag P x i)
  rcases i with ((r|r)|(⟨u,v,j⟩|i))|b
  · exact h.rail_mark x r
  · exact read_blank _
  · simp only [tag,axis,Sum.elim_inl,Sum.elim_inr,atEntry,entry,h.term_get u v j]
    by_cases e : u = x <;>
      simp [Encoder.read,h.lamp_name,Layout.leftTag,
        termCode,e,mark]
  · exact h.read_spot x i
  · exact read_blank _

theorem col_tag (x : Layout.Label Γ E σ) (i : Layout.Axis P) :
    tag true (h.lamp x) (h.axis i) = h.mark (((Layout.board P).col x).tag i) := by
  change _ = h.mark (Layout.rightTag P x i)
  rcases i with ((r|r)|(⟨u,v,j⟩|i))|b
  · exact read_blank _
  · exact h.rail_mark x r
  · simp only [tag,axis,Sum.elim_inl,Sum.elim_inr,atEntry,entry,h.term_get u v j]
    by_cases e : v = x <;>
      simp [Encoder.read,h.lamp_name,Layout.rightTag,
        termCode,e,mark]
  · exact h.read_spot x i
  · exact read_blank _

end RankUniversal.Graphs.Encodes
