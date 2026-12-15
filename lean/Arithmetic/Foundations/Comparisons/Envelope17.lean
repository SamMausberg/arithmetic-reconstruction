import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Bounds.Defs

/-!
# A price table, and an order on the sets of optimal answers

These arguments use the cost table furnished by the constructions, not
the internal coordinates of a list or a tournament.  No uniqueness of
an optimum is assumed.  The distance can even be asymmetric.
-/
namespace Envelope17

variable {X A W : Type*}

/-- The infimum formula is equivalent to the directed Lipschitz
inequality. The diagonal witnesses attainment. -/
theorem envelope (d : X → X → ℕ) (f : X → ℕ)
    (zero : ∀ x, d x x = 0) :
    (∀ x y, f x ≤ f y + d x y) ↔
      ∀ x, IsLeast (Set.range fun y => f y + d x y) (f x) := by
  constructor
  · intro h x
    refine ⟨⟨x, by simp [zero]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact h x y
  · intro h x y
    exact (h x).2 ⟨y, rfl⟩

/-- An optimal marked answer at x has full possible cost increase at b.
Every answer has at most that increase. Together these two facts exactly
characterize inclusion of the optimal sets. -/
theorem inclusion_iff (p : X → A → ℕ) (f : X → ℕ) (d : X → X → ℕ)
    (lower : ∀ x a, f x ≤ p x a)
    (change : ∀ b x a, p b a ≤ p x a + d b x)
    (mark : ∀ x, ∃ a, p x a = f x ∧ ∀ b, p b a = f x + d b x)
    (x b : X) :
    {a | p x a = f x} ⊆ {a | p b a = f b} ↔
      f b = f x + d b x := by
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := mark x
    have ht : p b a = f b := h (a := a) ha
    exact ht.symm.trans (hb b)
  · intro h a ha
    change p x a = f x at ha
    change p b a = f b
    exact le_antisymm ((change b x a).trans (by rw [ha, h])) (lower b a)

/-- Decode the same word from the same answer regardless of the question.
A marked representative for a word is optimal at every covered index.
These two one-sided maps suffice, even with repeated answers. -/
theorem nerve (optimal : X → A → Prop) (face : W → Set X)
    (decode : A → W) (mark : W → A)
    (read : ∀ x a, optimal x a → x ∈ face (decode a))
    (write : ∀ x w, x ∈ face w → optimal x (mark w))
    (S : Set X) :
    (∃ a, ∀ x ∈ S, optimal x a) ↔ ∃ w, S ⊆ face w := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨decode a, fun x hx => read x a (h x hx)⟩
  · rintro ⟨w, h⟩
    exact ⟨mark w, fun x hx => write x w (h hx)⟩

section Faces

variable {ι : Type*} [DecidableEq ι]

def dist (s t : Finset ι) := (s \ t).card + (t \ s).card

lemma split (s t : Finset ι) : (s \ t).card + (s ∩ t).card = s.card := by
  exact Finset.card_sdiff_add_card_inter s t

/-- Cost of a marked basis for a permitted face. -/
theorem rank_charge (m : ℕ) (s t : Finset ι) (ht : t.card ≤ m) :
    2 * (m - t.card) + 2 * dist s t + 4 * (s ∩ t).card = 2*m + 2*s.card := by
  have h := split s t
  have k := split t s
  rw [Finset.inter_comm t s] at k
  unfold dist
  omega

/-- For a circuit with no private bits in its public registers, the
two optimizations have precisely the same minimizers. -/
theorem same_minimizers (m : ℕ) (s t u : Finset ι)
    (ht : t.card ≤ m) (hu : u.card ≤ m) :
    2 * (m - t.card) + 2 * dist s t ≤ 2 * (m - u.card) + 2 * dist s u ↔
    (s \ t).card ≤ (s \ u).card := by
  have := rank_charge m s t ht
  have := rank_charge m s u hu
  have := split s t
  have := split s u
  omega

end Faces
end Envelope17
