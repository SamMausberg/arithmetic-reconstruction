import Arithmetic.Rank.Profiles.RootBoard

/-! Uniform decoding errors for all positions of the two sorts of vertices. -/
namespace RankGap.Decoder
open Module Transfer NCPoly
noncomputable section

def wireError (d : ℕ) := 2 * (orientationCost*d)
def hubError (I : Type*) [Fintype I] (d : ℕ) := Fintype.card I * wireError d + d
def cellError (I : Type*) [Fintype I] (d : ℕ) := 4 * wireError d + 2 * hubError I d

namespace Scheme

variable {I Γ K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {F : SlotFit I K V W} {d : ℕ}
  (O : Oriented F d) (R : Reversal O.p) (S : Scheme I Γ) (x : Vertex K V W)

/-- The named matrices are read from the positive occurrence of each symbol. -/
def rowValues (g : Γ) := pos O R x S.hub (S.key false (some g))

def colValues (g : Γ) := neg O R x S.hub (S.key false (some g))

variable {S x}
variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem Legal.posKey (h : S.Legal false F x)
    {i : I} {b : Bool} {z : Option Γ} (hi : S.tag i = .term b z) :
    Near (pos O R x S.hub i) (pos O R x S.hub (S.key false z)) (2 * wireError d) := by
  have hp : Mark.Link (S.tag i) (S.tag (S.key (!b) z)) := by
    rw [hi, S.occur]
    exact .pair b z
  have hh := h.posWire O R hp
  cases b
  · have h' : Mark.Link (S.tag (S.key true z)) (S.tag (S.key false z)) := by
      rw [S.occur, S.occur]
      exact .pair true z
    rw [two_mul]
    exact hh.trans (h.posWire O R h')
  · exact hh.mono (by unfold wireError; omega)

theorem Legal.negKey (h : S.Legal true F x)
    {i : I} {b : Bool} {z : Option Γ} (hi : S.tag i = .term b z) :
    Near (neg O R x S.hub i) (if b then -(neg O R x S.hub (S.key false z))
    else neg O R x S.hub (S.key false z)) (2 * wireError d) := by
  have hp : Mark.Link (S.tag i) (S.tag (S.key (!b) z)) := by
    rw [hi, S.occur]
    exact .pair b z
  have hh := h.negWire O R hp
  cases b
  · have h' : Mark.Link (S.tag (S.key true z)) (S.tag (S.key false z)) := by
      rw [S.occur, S.occur]
      exact .pair true z
    have h'' := (h.negWire O R h').neg
    rw [neg_neg] at h''
    rw [two_mul]
    exact hh.trans h''
  · exact hh.mono (by unfold wireError; omega)

variable [Fintype I]

theorem Legal.baseNear {col : Bool} (h : S.Legal col F x) (hd : dimFits O) :
    Near (pos O R x S.hub S.hub) 1 (2 * hubError I d) := by
  have hu : Near (O.Q S.hub x * O.P S.hub x) 1 (hubError I d) :=
    hub_near O hd h.aux S.hub (h.loss O)
  have ha := (split O R).join_near hu hu
  rw [Split.join_one] at ha
  rw [two_mul]
  exact ha

theorem Legal.posUnit (h : S.Legal false F x) (hd : dimFits O) :
    Near (pos O R x S.hub (S.key false none)) 1 (2 * wireError d + 2 * hubError I d) := by
  have h₁ : Mark.Link (S.tag (S.key false none)) (S.tag (S.key true none)) := by
    rw [S.occur, S.occur]
    exact .pair false none
  have h₂ : Mark.Link (S.tag (S.key true none)) (S.tag S.hub) := by
    rw [S.occur, S.hub_tag]
    exact .pin
  rw [two_mul]
  exact ((h.posWire O R h₁).trans (h.posWire O R h₂)).trans (h.baseNear O R hd)

theorem Legal.negUnit (h : S.Legal true F x) (hd : dimFits O) :
    Near (neg O R x S.hub (S.key false none)) 1 (2 * wireError d + 2 * hubError I d) := by
  have h₁ : Mark.Link (S.tag (S.key false none)) (S.tag (S.key true none)) := by
    rw [S.occur, S.occur]
    exact .pair false none
  have h₂ : Mark.Link (S.tag (S.key true none)) (S.tag S.hub) := by
    rw [S.occur, S.hub_tag]
    exact .pin
  have h₃ := (h.negWire O R h₂).neg
  rw [neg_neg] at h₃
  rw [two_mul]
  exact ((h.negWire O R h₁).trans h₃).trans (h.baseNear O R hd)

theorem Legal.posValue (h : S.Legal false F x) (hd : dimFits O) (i : I) :
    Near (pos O R x S.hub i) ((S.tag i).row (S.rowValues O R x)) (cellError I d) := by
  cases he : S.tag i with
  | empty =>
    obtain ⟨hp,hq⟩ := h.blank O he
    simp [pos, rowPart, colPart, hp, hq, Mark.row, Near]
  | base =>
    rw [(S.base _).mp he]
    exact (h.baseNear O R hd).mono (by unfold cellError; omega)
  | term b z =>
    have hu := h.posKey O R he
    cases z with
    | some g => exact hu.mono (by unfold cellError; omega)
    | none => exact (hu.trans (h.posUnit O R hd)).mono (by unfold cellError; omega)

theorem Legal.negValue (h : S.Legal true F x) (hd : dimFits O) (i : I) :
    Near (neg O R x S.hub i) ((S.tag i).col (S.colValues O R x)) (cellError I d) := by
  cases he : S.tag i with
  | empty =>
    obtain ⟨hp,hq⟩ := h.blank O he
    simp [neg, rowPart, colPart, hp, hq, Mark.col, Near]
  | base =>
    rw [(S.base _).mp he]
    exact (h.baseNear O R hd).mono (by unfold cellError; omega)
  | term b z =>
    have hu := h.negKey O R he
    cases z with
    | some g => exact hu.mono (by unfold cellError; omega)
    | none =>
      have ht := h.negUnit O R hd
      cases b
      · exact (hu.trans ht).mono (by unfold cellError; omega)
      · exact (hu.trans ht.neg).mono (by unfold cellError; omega)

end Scheme
end
end RankGap.Decoder
