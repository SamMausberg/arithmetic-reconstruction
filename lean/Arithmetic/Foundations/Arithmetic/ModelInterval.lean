import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-! Interval projection from the two rectangle identities and a chain inequality.
The distance argument uses squared distances (natural numbers for integral weights).
It does not assume a modular lattice. -/
namespace ModelInterval

variable {M : Type*} [Lattice M] (s : M → M → ℕ)

structure Geometry : Prop where
  sym : ∀ x y, s x y = s y x
  sep : ∀ x y, s x y = 0 → x = y
  join : ∀ x y, s x y = s x (x ⊔ y) + s (x ⊔ y) y
  meet : ∀ x y, s x y = s x (x ⊓ y) + s (x ⊓ y) y
  chain : ∀ {x y z}, x ≤ y → y ≤ z → s x y + s y z ≤ s x z

variable {s} (h : Geometry s) {l u x y : M}
include h

theorem lower (hl : l ≤ y) (x : M) :
    s x (x ⊔ l) + s (x ⊔ l) y ≤ s x y := by
  have e : x ⊔ l ⊔ y = x ⊔ y := by rw [sup_assoc, sup_eq_right.mpr hl]
  have f := h.chain (le_sup_left : x ≤ x ⊔ l) (sup_le_sup_left hl x)
  have g := h.join (x ⊔ l) y
  rw [e] at g
  linarith [h.join x y]

theorem upper (hu : y ≤ u) (x : M) :
    s x (x ⊓ u) + s (x ⊓ u) y ≤ s x y := by
  have e : x ⊓ u ⊓ y = x ⊓ y := by rw [inf_assoc, inf_eq_right.mpr hu]
  have f := h.chain (inf_le_inf_left x hu) (inf_le_left : x ⊓ u ≤ x)
  rw [h.sym (x ⊓ y) (x ⊓ u), h.sym (x ⊓ u) x, h.sym (x ⊓ y) x] at f
  have g := h.meet (x ⊓ u) y
  rw [e] at g
  linarith [h.meet x y]

theorem project (hl : l ≤ y) (hu : y ≤ u) (x : M) :
    s x ((x ⊔ l) ⊓ u) + s ((x ⊔ l) ⊓ u) y ≤ s x y := by
  have e : x ⊔ ((x ⊔ l) ⊓ u) = x ⊔ l := by
    exact le_antisymm (sup_le le_sup_left inf_le_left)
      (sup_le_sup_left (le_inf le_sup_right (hl.trans hu)) x)
  have g := h.join x ((x ⊔ l) ⊓ u)
  rw [e] at g
  linarith [lower h hl x, upper h hu (x ⊔ l)]

theorem modular (hlu : l ≤ u) (x : M) :
    (x ⊔ l) ⊓ u = (x ⊓ u) ⊔ l := by
  let b := (x ⊔ l) ⊓ u
  let c := (x ⊓ u) ⊔ l
  have lb : l ≤ b := le_inf le_sup_right hlu
  have bu : b ≤ u := inf_le_right
  have cu : c ≤ u := sup_le inf_le_right hlu
  have e : x ⊓ c = x ⊓ u :=
    le_antisymm (inf_le_inf_left x cu) (le_inf inf_le_left le_sup_left)
  have g := h.meet x c
  rw [e] at g
  have f : s x b + s b c ≤ s x c := project h le_sup_right cu x
  change b = c
  apply h.sep
  have d : s x (x ⊓ u) + s (x ⊓ u) b ≤ s x b := upper h bu x
  have k : s (x ⊓ u) c + s c b ≤ s (x ⊓ u) b := lower h lb (x ⊓ u)
  omega

end ModelInterval
