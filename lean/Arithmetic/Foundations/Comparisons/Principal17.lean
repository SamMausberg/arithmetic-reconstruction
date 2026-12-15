import Mathlib.Data.Set.Lattice
import Mathlib.Order.Basic

/-!
# The universal part of the price obstruction

The distance already includes the Lipschitz coefficient. In the last
two results the anchor is obtained from the decoded word by changing
exactly the positions carrying nonzero free data. The construction
of those data from the linear representation is a written proof.
-/
namespace Principal17

variable {X A : Type*}

def tight (p : X → ℕ) (d : X → X → ℕ) (x y : X) := p y = p x + d x y

theorem trans {p : X → ℕ} {d : X → X → ℕ}
    (lip : ∀ x y, p y ≤ p x + d x y)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    {x y z : X} (h : tight p d x y) (k : tight p d y z) : tight p d x z := by
  unfold tight at *
  have := lip x z
  have := triangle x y z
  omega

theorem antisymm {p : X → ℕ} {d : X → X → ℕ}
    (sep : ∀ x y, d x y = 0 → x = y)
    {x y : X} (h : tight p d x y) (k : tight p d y x) : x = y := by
  unfold tight at *
  apply sep
  omega

variable (p : X → ℕ) (d : X → X → ℕ) (cost : A → X → ℕ)
  (lower : ∀ a b, p b ≤ cost a b)
  (change : ∀ a b c, cost a c ≤ cost a b + d b c)

include lower change in
theorem transport {a : A} {x b : X} (hx : cost a x = p x)
    (ord : tight p d x b) : cost a b = p b := by
  unfold tight at ord
  have := change a x b
  have := lower a b
  omega

/-- A word attaining the envelope at b, split at an intermediate point
x. The data at x allow the indicated bound for the same answer. -/
theorem split {y x b : X} {a : A} {c : ℕ}
    (low : p x ≤ cost a x) (lip : p b ≤ p x + d x b)
    (mark : cost a x ≤ c + d y x)
    (path : d y b = d y x + d x b)
    (opt : p b = c + d y b) :
    cost a x = p x ∧ tight p d x b := by
  unfold tight
  omega

include lower change in
theorem incidence (hit : ∀ x, ∃ a, cost a x = p x)
    (anchor : A → X)
    (least : ∀ a b, cost a b = p b → tight p d (anchor a) b)
    (S : Set X) :
    (∃ a, ∀ b ∈ S, cost a b = p b) ↔ ∃ x, ∀ b ∈ S, tight p d x b := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨anchor a, fun b hb => least a b (h b hb)⟩
  · rintro ⟨x, h⟩
    obtain ⟨a, ha⟩ := hit x
    exact ⟨a, fun b hb => transport p d cost lower change ha (h b hb)⟩

/-- Each other realization of the same price admits a map of answers
out of the anchored one, preserving the whole optimality relation. -/
theorem universal {B : Type*} (other : B → X → ℕ)
    (low : ∀ a b, p b ≤ other a b)
    (chg : ∀ a b c, other a c ≤ other a b + d b c)
    (hit : ∀ x, ∃ a, other a x = p x)
    (anchor : A → X)
    (least : ∀ a b, cost a b = p b → tight p d (anchor a) b) :
    ∃ F : A → B, ∀ a b, cost a b = p b → other (F a) b = p b := by
  let f := fun x => Classical.choose (hit x)
  refine ⟨fun a => f (anchor a), fun a b h => ?_⟩
  exact transport p d other low chg (Classical.choose_spec (hit (anchor a))) (least a b h)
end Principal17
