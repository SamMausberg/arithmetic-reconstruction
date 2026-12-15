import Mathlib.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The submodular step of the simultaneous filtration test. A modular
function w agrees with f on a chain of covers. This is the intrinsic
form of assigning every point its marginal when inserted.
-/

namespace Merge15

variable {L : Type*} [Lattice L]

def Submod (f : L → ℤ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

def Modular (w : L → ℤ) : Prop :=
  ∀ x y, w (x ⊓ y) + w (x ⊔ y) = w x + w y

inductive Prefix (f w : L → ℤ) : L → Prop
  | start {x} : (∀ z : L, x ≤ z) → w x = f x → Prefix f w x
  | step {x y} : Prefix f w x → x ≤ y →
      (∀ z, x ≤ z → z ≤ y → z = x ∨ z = y) → w y = f y → Prefix f w y

variable {f w : L → ℤ}

theorem minorant (hf : Submod f) (hw : Modular w) {x : L}
    (h : Prefix f w x) : w x = f x ∧ ∀ z ≤ x, w z ≤ f z := by
  induction h with
  | @start x bot eq =>
    refine ⟨eq, fun z hz => ?_⟩
    rw [le_antisymm hz (bot z), eq]
  | @step x y _ hxy cover ey ih =>
    refine ⟨ey, fun z hz => ?_⟩
    rcases cover (x ⊔ z) le_sup_left (sup_le hxy hz) with e | e
    · exact ih.2 z (sup_eq_left.mp e)
    · have hi := ih.2 (x ⊓ z) inf_le_left
      have h1 := hf x z
      have h2 := hw x z
      rw [e] at h1 h2
      linarith [ih.1]

/-- A possibly infinite set of generators. -/
inductive Generated (s : Set L) : L → Prop
  | gen {x} : x ∈ s → Generated s x
  | join {x y} : Generated s x → Generated s y → Generated s (x ⊔ y)
  | meet {x y} : Generated s x → Generated s y → Generated s (x ⊓ y)

theorem tight (hf : Submod f) (hw : Modular w) (h : ∀ z, w z ≤ f z)
    {x y : L} (hx : w x = f x) (hy : w y = f y) :
    w (x ⊓ y) = f (x ⊓ y) ∧ w (x ⊔ y) = f (x ⊔ y) := by
  constructor <;> linarith [h (x ⊓ y), h (x ⊔ y), hw x y, hf x y]

theorem rigidity (hf : Submod f) (hw : Modular w) {top : L}
    (all : ∀ z, z ≤ top) (chain : Prefix f w top)
    {s : Set L} (spans : ∀ z, Generated s z)
    (agree : ∀ z ∈ s, w z = f z) : f = w := by
  have less := fun z => (minorant hf hw chain).2 z (all z)
  suffices ∀ z, Generated s z → w z = f z from funext fun z => (this z (spans z)).symm
  intro z hz
  induction hz with
  | gen h => exact agree _ h
  | join _ _ ha hb => exact (tight hf hw less ha hb).2
  | meet _ _ ha hb => exact (tight hf hw less ha hb).1

open Finset

/-- One sum of slacks on the generators tests modularity everywhere. -/
theorem zero_iff (hf : Submod f) (hw : Modular w) {top : L}
    (all : ∀ z, z ≤ top) (chain : Prefix f w top)
    (s : Finset L) (spans : ∀ z, Generated (s : Set L) z) :
    (∑ z ∈ s, (f z - w z)) = 0 ↔ f = w := by
  constructor
  · intro hz
    apply rigidity hf hw all chain spans
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := s) (f := fun z => f z - w z)
      (fun z _ => sub_nonneg.mpr ((minorant hf hw chain).2 z (all z)))).mp hz
    exact fun z hzs => (sub_eq_zero.mp (h z hzs)).symm
  · rintro rfl
    simp

/-- Polarization removes the square of the total degree in the passage
from ranked flags to digit weights. All inputs are unnormalized moments. -/
theorem polarize (A B X Y T U P Q K C : ℤ)
    (xy : P = X + Y + 2*T) (ab : Q = A + B + 2*U) (a b : ℤ)
    (ha : A = K*X + C*a^2) (hb : B = K*Y + C*b^2)
    (hp : Q = K*P + C*(a+b)^2) : U = K*T + C*a*b := by
  rw [xy] at hp
  rw [ha,hb] at ab
  nlinarith

end Merge15
