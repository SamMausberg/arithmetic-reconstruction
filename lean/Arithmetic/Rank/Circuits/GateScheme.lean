import Arithmetic.Rank.Circuits.GateRigBan

/-! Extracting the forbidden incident frame vertices of a scheme. -/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder RankGap.Transfer

namespace Encoder

def wire (b : Bool) (p : Coord × Coord) : ℕ :=
  let q := (some p.1.1,some p.2.1)
  if b then row q else col q

def unused (b : Bool) (x : Lamp) (a : Coord) : Bool :=
  decide (tag b x a = empty)

def link (b : Bool) (x : Lamp) (p : Coord × Coord) : Bool :=
  isLinked (tag b x p.1) (tag b x p.2)

def pins (C : GateData) (b : Bool) (x : Lamp) : List ℕ :=
  anchor none :: (((axes C).filter (unused b x)).map (fun a => anchor (some a.1)) ++
    (((axes C) ×ˢ (axes C)).filter (link b x)).map (wire b))

def watch (C : GateData) : List ℕ :=
  anchor none :: ((axes C).filter (fun a => !a.2.1)).map (fun a => anchor (some a.1))

section
open Primrec

theorem wire_prim (b : Bool) : Primrec (wire b) := by
  have hp : Primrec (fun p : Coord × Coord => (some p.1.1,some p.2.1)) :=
    pair (option_some.comp (fst.comp fst)) (option_some.comp (fst.comp snd))
  cases b
  · exact col_prim.comp hp
  · exact row_prim.comp hp

theorem unused_prim (b : Bool) : Primrec₂ (unused b) :=
  Primrec₂.mk (Primrec.eq.comp ((tag_prim b).comp fst snd) (const empty)).decide

theorem link_prim (b : Bool) : Primrec₂ (link b) :=
  Primrec₂.mk (linked_prim.comp ((tag_prim b).comp fst (fst.comp snd))
    ((tag_prim b).comp fst (snd.comp snd)))

theorem pins_prim (b : Bool) : Primrec₂ (fun C x => pins C b x) := by
  apply Primrec₂.mk
  have a := axes_prim.comp (@fst GateData Lamp _ _)
  exact list_cons.comp (const (anchor none)) (list_append.comp
    (PR.map (PR.filter a (Primrec₂.mk ((unused_prim b).comp (snd.comp fst) snd)))
      (anchor_prim.comp (option_some.comp fst)))
    (PR.map (PR.filter (PR.product a a) (Primrec₂.mk ((link_prim b).comp (snd.comp fst) snd)))
      (wire_prim b)))

theorem watch_prim : Primrec watch :=
  list_cons.comp (const (anchor none))
    (PR.map (PR.filter axes_prim (Primrec₂.mk
      ((dom_bool Bool.not).comp (fst.comp (snd.comp snd)))))
      (anchor_prim.comp (option_some.comp fst)))

end
end Encoder

namespace Encodes
open Encoder

variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

theorem wire_name (b : Bool) (i j : Layout.Axis P) :
    wire b (h.axis i,h.axis j) =
      node h.name (if b then .R (some i) (some j) else .C (some i) (some j)) := by
  cases b <;> rfl

theorem pin_iff (b : Bool) (x : Layout.Label Γ E σ) (S : Scheme (Layout.Axis P) Γ)
    (ht : ∀ i, tag b (h.lamp x) (h.axis i) = h.mark (S.tag i)) (z : RigNode (Layout.Axis P)) :
    node h.name z ∈ pins C b (h.lamp x) ↔ S.Ban b z := by
  have inj := node_inj h.name h.name_inj
  rw [pins,List.mem_cons,List.mem_append,h.listsAxes.selectMap,
    (h.listsAxes.product h.listsAxes).selectMap]
  constructor
  · rintro (he|⟨i,hu,he⟩|⟨⟨i,j⟩,hl,he⟩)
    · have he' : z = .anchor none := inj he
      rw [he']
      exact .aux
    · have he' : z = .anchor (some i) := inj he.symm
      rw [he']
      exact .blank i (by simpa [unused,ht,h.mark_empty] using hu)
    · simp only [h.wire_name] at he
      rw [inj he.symm]
      exact .wire i j (by simpa [link,ht,h.mark_link] using hl)
  · intro hz
    cases hz with
    | aux => exact .inl rfl
    | blank i hi => exact .inr (.inl ⟨i,by simp [unused,ht,h.mark_empty,hi],rfl⟩)
    | wire i j hij =>
      exact .inr (.inr ⟨(i,j),by simp [link,ht,h.mark_link,hij],h.wire_name b i j⟩)

theorem row_pin (x : Layout.Label Γ E σ) (z : RigNode (Layout.Axis P)) :
    node h.name z ∈ pins C false (h.lamp x) ↔ ((Layout.board P).row x).Ban false z :=
  h.pin_iff false x _ (h.row_tag x) z

theorem col_pin (x : Layout.Label Γ E σ) (z : RigNode (Layout.Axis P)) :
    node h.name z ∈ pins C true (h.lamp x) ↔ ((Layout.board P).col x).Ban true z :=
  h.pin_iff true x _ (h.col_tag x) z

theorem watch_iff (z : RigNode (Layout.Axis P)) :
    node h.name z ∈ watch C ↔ (Layout.board P).test (.inl z) := by
  have inj := node_inj h.name h.name_inj
  rw [watch,List.mem_cons,h.listsAxes.selectMap]
  constructor
  · rintro (he|⟨i,hw,he⟩)
    · have he' : z = .anchor none := inj he
      rw [he']
      exact True.intro
    · have he' : z = .anchor (some i) := inj he.symm
      rw [he']
      intro hi
      simp [(h.axis_spot i).mpr hi] at hw
  · intro hz
    cases z with
    | anchor i =>
      cases i with
      | none => exact .inl rfl
      | some i =>
        right
        refine ⟨i,?_,rfl⟩
        change i ∉ Set.range (Layout.board P).spot at hz
        simpa using (show (h.axis i).2.1 ≠ true from mt (h.axis_spot i).mp hz)
    | _ => exact False.elim hz

end Encodes
end RankUniversal.Graphs
