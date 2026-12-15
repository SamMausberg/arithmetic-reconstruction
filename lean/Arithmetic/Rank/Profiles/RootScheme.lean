import Arithmetic.Rank.Profiles.RootProjection
import Arithmetic.Rank.Profiles.NCGates

/-!
# Local constraints on the coordinates of one vertex

Each letter has two identified occurrences. On a row they have the
same sign, on a column they have opposite signs. The distinguished
letter none is pinned to the identity.
-/
namespace RankGap.Decoder
open Module Transfer NCPoly
noncomputable section

inductive Mark (Γ : Type*)
  | empty
  | base
  | term (neg : Bool) (z : Option Γ)
  deriving DecidableEq

namespace Mark

variable {Γ A : Type*} [Ring A]

def row (X : Γ → A) : Mark Γ → A
  | empty => 0
  | base => 1
  | term _ i => readVar X i

def col (X : Γ → A) : Mark Γ → A
  | empty => 0
  | base => 1
  | term s i => if s then -readVar X i else readVar X i

inductive Link : Mark Γ → Mark Γ → Prop
  | pair (s : Bool) (i : Option Γ) : Link (.term s i) (.term (!s) i)
  | pin : Link (.term true none) .base

theorem Link.ne {a b : Mark Γ} (h : Link a b) : a ≠ b := by
  cases h with
  | pair s _ => cases s <;> simp
  | pin => exact fun h ↦ nomatch h

theorem Link.first {a b : Mark Γ} (h : Link a b) : a ≠ .base := by
  cases h <;> exact fun h ↦ nomatch h

theorem Link.rows {a b : Mark Γ} (h : Link a b) (X : Γ → A) : a.row X = b.row X := by
  cases h <;> rfl

theorem Link.cols {a b : Mark Γ} (h : Link a b) (X : Γ → A) : a.col X + b.col X = 0 := by
  cases h with
  | pair s _ => cases s <;> simp [col]
  | pin => simp [col]

end Mark

structure Scheme (I Γ : Type*) where
  tag : I → Mark Γ
  hub : I
  key : Bool → Option Γ → I
  base : ∀ i, tag i = .base ↔ i = hub
  occur : ∀ s z, tag (key s z) = .term s z

namespace Scheme

variable {I Γ : Type*} (S : Scheme I Γ)

theorem hub_tag : S.tag S.hub = .base := (S.base _).mpr rfl

theorem link_or_empty (i : I) (hi : i ≠ S.hub) :
    S.tag i = .empty ∨ ∃ j, Mark.Link (S.tag i) (S.tag j) := by
  cases he : S.tag i with
  | empty => exact Or.inl rfl
  | base => exact (hi ((S.base _).mp he)).elim
  | term b z =>
    right
    exact ⟨S.key (!b) z, by rw [S.occur]; exact .pair b z⟩

theorem ne_of_link {i j : I} (h : Mark.Link (S.tag i) (S.tag j)) : i ≠ j :=
  fun e ↦ h.ne (congrArg S.tag e)

/-- The boolean selects a column vertex if true and a row vertex otherwise. -/
inductive Ban (col : Bool) : RigNode I → Prop
  | aux : Ban col (.anchor none)
  | blank (i : I) (h : S.tag i = .empty) : Ban col (.anchor (some i))
  | wire (i j : I) (h : Mark.Link (S.tag i) (S.tag j)) :
      Ban col (if col then .R (some i) (some j) else .C (some i) (some j))

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {F : SlotFit I K V W} {d : ℕ}

def Legal (col : Bool) (F : SlotFit I K V W) (x : Vertex K V W) : Prop :=
  ∀ z, S.Ban col z → (F.v z).apart x

variable {S} {x : Vertex K V W} {col : Bool} (O : Oriented F d)

theorem Legal.aux (h : S.Legal col F x) : (F.anchor none).apart x := h _ .aux

theorem Legal.blank (h : S.Legal col F x) {i : I} (hi : S.tag i = .empty) :
    O.P i x = 0 ∧ O.Q i x = 0 := kill_coordinates O (h _ (.blank i hi))

theorem Legal.rowLink (h : S.Legal false F x) {i j : I} (hij : Mark.Link (S.tag i) (S.tag j)) :
    (F.C (some i) (some j)).apart x := h _ (.wire i j hij)

theorem Legal.colLink (h : S.Legal true F x) {i j : I} (hij : Mark.Link (S.tag i) (S.tag j)) :
    (F.R (some i) (some j)).apart x := h _ (.wire i j hij)

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem Legal.rowLoss (h : S.Legal false F x) {i : I} (hi : i ≠ S.hub) :
    rk (O.P i x * O.q) ≤ orientationCost*d ∧ rk (O.p * O.Q i x) ≤ orientationCost*d := by
  rcases S.link_or_empty i hi with he | ⟨j, hj⟩
  · obtain ⟨h₁,h₂⟩ := h.blank O he
    simp [h₁,h₂]
  · obtain ⟨_,h₁,_,h₂⟩ := O.Clink (S.ne_of_link hj) (h.rowLink hj)
    exact ⟨h₂, h₁⟩

theorem Legal.colLoss (h : S.Legal true F x) {i : I} (hi : i ≠ S.hub) :
    rk (O.P i x * O.p) ≤ orientationCost*d ∧ rk (O.q * O.Q i x) ≤ orientationCost*d := by
  rcases S.link_or_empty i hi with he | ⟨j, hj⟩
  · obtain ⟨h₁,h₂⟩ := h.blank O he
    simp [h₁,h₂]
  · obtain ⟨_,h₁,_,h₂⟩ := O.Rlink (S.ne_of_link hj) (h.colLink hj)
    exact ⟨h₂, h₁⟩

omit [FiniteDimensional K W] in
theorem loss_bound {a b p q : End K V} {e : ℕ} (hs : p+q=1)
    (h₁ : rk (a*p) ≤ e) (h₂ : rk (q*b) ≤ e) : rk (a*b) ≤ 2 * e := by
  have he : a*b = a*p*b + a*(q*b) := by rw [← mul_assoc a q b, ← add_mul,
    ← mul_add, hs, mul_one]
  rw [he, two_mul]
  exact (rk_add _ _).trans (Nat.add_le_add ((rk_mul_left _ _).trans h₁)
    ((rk_mul_right _ _).trans h₂))

theorem Legal.loss (h : S.Legal col F x) (i : I) (hi : i ≠ S.hub) :
    rk (O.P i x * O.Q i x) ≤ 2 * (orientationCost*d) := by
  cases col
  · obtain ⟨h₁,h₂⟩ := h.rowLoss O hi
    exact loss_bound ((add_comm _ _).trans O.total) h₁ h₂
  · obtain ⟨h₁,h₂⟩ := h.colLoss O hi
    exact loss_bound O.total h₁ h₂

def split (R : Reversal O.p) : Split K V := ⟨O.p, O.pid, R⟩

variable (R : Reversal O.p)

/-- A row and a column are decoded using opposite corner orders. -/
def pos (O : Oriented F d) (R : Reversal O.p) (x : Vertex K V W) (hub i : I) : End K V :=
  (split O R).join (rowPart O x hub i) (colPart O x hub i)

def neg (O : Oriented F d) (R : Reversal O.p) (x : Vertex K V W) (hub i : I) : End K V :=
  (split O R).join (colPart O x hub i) (rowPart O x hub i)

theorem Legal.posWire (h : S.Legal false F x) {i j : I} (hj : Mark.Link (S.tag i) (S.tag j)) :
    Near (pos O R x S.hub i) (pos O R x S.hub j) (2 * (orientationCost*d)) := by
  obtain ⟨h₁,_,h₂,_⟩ := O.Clink (S.ne_of_link hj) (h.rowLink hj)
  change Near (O.Q i x) (O.q * O.Q j x) _ at h₁
  change Near (O.P i x) (O.P j x * O.p) _ at h₂
  have h₃ := (split O R).join_near (h₂.left (O.Q S.hub x)) (h₁.right (O.P S.hub x))
  unfold pos rowPart colPart
  rw [two_mul, ← (split O R).join_row (O.Q S.hub x * O.P j x) (O.Q j x * O.P S.hub x)]
  change Near _ ((split O R).join (_ * O.p) (O.q * _)) _
  rw [mul_assoc, ← mul_assoc O.q]
  exact h₃

theorem Legal.negWire (h : S.Legal true F x) {i j : I} (hj : Mark.Link (S.tag i) (S.tag j)) :
    Near (neg O R x S.hub i) (-(neg O R x S.hub j)) (2 * (orientationCost*d)) := by
  obtain ⟨h₁,_,h₂,_⟩ := O.Rlink (S.ne_of_link hj) (h.colLink hj)
  rw [← sub_neg_eq_add] at h₁ h₂
  change Near (O.Q i x) (-(O.p * O.Q j x)) _ at h₁
  change Near (O.P i x) (-(O.P j x * O.q)) _ at h₂
  have h₃ := (split O R).join_near (h₁.right (O.P S.hub x)) (h₂.left (O.Q S.hub x))
  unfold neg colPart rowPart
  rw [two_mul, ← (split O R).join_col (O.Q j x * O.P S.hub x) (O.Q S.hub x * O.P j x)]
  change Near _ (-((split O R).join (O.p * _) (_ * O.q))) _
  rw [← (split O R).join_neg, ← mul_assoc O.p, mul_assoc _ _ O.q]
  simp only [neg_mul, mul_neg] at h₃
  exact h₃

end Scheme
end
end RankGap.Decoder
