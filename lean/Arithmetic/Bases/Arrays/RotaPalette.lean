import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# A simultaneous palette shift for bipartite multigraphs

The positive colors at a left vertex are a full interval. During a
descending sweep, vertices of the current degree initiate alternating
paths. All right endpoints preserve their palettes except for the
possible replacement of the current color by zero.
-/
noncomputable section
namespace Rota.Shift
open Set Classical

variable {A B E : Type*} {l : E → A} {r : E → B} {d : A → ℕ} {c : E → ℕ} {k : ℕ}

/-- The required palette at a vertex of degree u, when degrees above k
have already been processed. -/
def colors (k u : ℕ) : Set ℕ := if u ≤ k then Icc 1 u else Ico 0 u

/-- Left vertices in the components to be switched. -/
inductive Move (l : E → A) (r : E → B) (c : E → ℕ) (d : A → ℕ) (k : ℕ) : A → Prop
  | beginAt (a : A) : d a = k → Move l r c d k a
  | next (e f : E) : Move l r c d k (l e) → c e = k → c f = 0 → r e = r f →
      Move l r c d k (l f)

def endMove (l : E → A) (r : E → B) (c : E → ℕ) (d : A → ℕ) (k : ℕ) (b : B) : Prop :=
  ∃ e, r e = b ∧ c e = k ∧ Move l r c d k (l e)

def change (p : Prop) (k : ℕ) : Equiv.Perm ℕ :=
  if p then Equiv.swap 0 k else Equiv.refl _

def newCol (l : E → A) (r : E → B) (c : E → ℕ) (d : A → ℕ) (k : ℕ) (e : E) : ℕ :=
  change (Move l r c d k (l e)) k (c e)

variable (hl : ∀ a, BijOn c {e | l e = a} (colors (k+1) (d a)))
    (hr : ∀ b, InjOn c {e | r e = b})

include hl in
lemma zero_degree {e : E} (hz : c e = 0) : k+1 < d (l e) := by
  have h := (hl (l e)).mapsTo (show e ∈ {f | l f = l e} from rfl)
  by_contra! h'
  simp [hz,colors,h'] at h

include hr in
lemma right_k {e : E} (he : c e = k+1) :
    Move l r c d (k+1) (l e) ↔ endMove l r c d (k+1) (r e) := by
  constructor
  · exact fun h => ⟨e,rfl,he,h⟩
  · rintro ⟨f,hf,hg,hm⟩
    have : f = e := hr (r e) (x₁:=f) (x₂:=e) hf rfl (hg.trans he.symm)
    exact this ▸ hm

include hl in
lemma right_zero {e : E} (he : c e = 0) :
    Move l r c d (k+1) (l e) ↔ endMove l r c d (k+1) (r e) := by
  constructor
  · have h (a : A) (h : Move l r c d (k+1) a) :
        ∀ f, l f = a → c f = 0 → endMove l r c d (k+1) (r f) := by
      cases h with
      | beginAt a h =>
        intro f hf hcf
        have hh := zero_degree hl hcf
        rw [hf,h] at hh
        omega
      | next u v hm hu hv huv =>
        intro f hf hcf
        have : f = v := (hl (l v)).injOn (x₁:=f) (x₂:=v) hf rfl (hcf.trans hv.symm)
        subst f
        exact ⟨u,huv,hu,hm⟩
    exact fun hm => h _ hm e rfl he
  · rintro ⟨f,hf,hg,hm⟩
    exact .next f e hm hg he hf

include hl hr in
lemma right_eq (e : E) :
    newCol l r c d (k+1) e = change (endMove l r c d (k+1) (r e)) (k+1) (c e) := by
  unfold newCol
  by_cases hz : c e = 0
  · rw [right_zero hl hz]
  by_cases hk : c e = k+1
  · rw [right_k hr hk]
  simp only [change]
  split_ifs <;> simp [Equiv.swap_apply_def,hz,hk]

include hl hr in
lemma right (b : B) : InjOn (newCol l r c d (k+1)) {e | r e = b} := by
  intro e he f hf h
  change r e = b at he
  change r f = b at hf
  rw [right_eq hl hr, right_eq hl hr, he,hf] at h
  exact hr b he hf ((change _ _).injective h)

include hl hr in
lemma allowed (e : E) : newCol l r c d (k+1) e = 0 ∨
    ∃ f, r f = r e ∧ c f = newCol l r c d (k+1) e := by
  rw [right_eq hl hr]
  unfold change
  by_cases hz : c e = 0
  · split
    · rename_i h
      obtain ⟨f,hf,hk,-⟩ := h
      exact Or.inr ⟨f,hf,by rw [hk,hz,Equiv.swap_apply_left]⟩
    exact Or.inl hz
  by_cases hk : c e = k+1
  · split
    · exact Or.inl (by rw [hk,Equiv.swap_apply_right])
    exact Or.inr ⟨e,rfl,rfl⟩
  exact Or.inr ⟨e,rfl,by split <;> simp [Equiv.swap_apply_def,hz,hk]⟩

end Rota.Shift
