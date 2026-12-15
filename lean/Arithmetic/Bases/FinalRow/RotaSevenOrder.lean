import Arithmetic.Bases.Exceptional.RotaBlockLift

/-!
# The four-coordinate obstruction

After normalizing one active column and its dual at each of four positions,
the off-diagonal entries on every triple define an order. Its middle
element leads to incompatible requirements on overlapping triples.
-/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

abbrev Idx := Fin 7
abbrev Tri := Fin 3
variable {K : Type*} [Field K] {I : Type*}

structure Data (I K : Type*) [Field K] where
  a : I → I → K
  b : I → I → K
  diag : ∀ i j, i ≠ j → a i j * b j i = 0
  eqn : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    a i j + b i j + b i k * a k j = 0

namespace Data
variable (X Y : Data I K) {i j k l : I}

def lt (i j : I) : Prop := i ≠ j ∧ (X.a i j ≠ 0 ∨ X.b i j ≠ 0)

def Mixed : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Y.a i j + X.b i j + X.b i k * Y.a k j ≠ 0

lemma paired (h : X.lt i j) (h' : X.lt j i) : X.a i j = 0 ↔ X.a j i = 0 := by
  constructor
  · intro z
    have hn := h.2.resolve_left (not_not.mpr z)
    exact (mul_eq_zero.mp (X.diag j i h'.1)).resolve_right hn
  · intro z
    have hn := h'.2.resolve_left (not_not.mpr z)
    exact (mul_eq_zero.mp (X.diag i j h.1)).resolve_right hn

lemma no_two (hik : i ≠ k) (hjk : j ≠ k) (h : X.lt i j) (h' : X.lt j i) : False := by
  have e := X.eqn i j k h.1 hik hjk
  have f := X.eqn j i k h'.1 hjk hik
  have hh : X.b i k * X.a k j ≠ 0 := by
    intro h0
    rw [h0,add_zero] at e
    rcases mul_eq_zero.mp (X.diag i j h.1) with ha|hb
    · rw [ha,zero_add] at e
      exact (h.2.resolve_left (not_not.mpr ha)) e
    have ha : X.a j i ≠ 0 := h'.2.resolve_right (not_not.mpr hb)
    have hb' := (mul_eq_zero.mp (X.diag j i h'.1)).resolve_left ha
    rw [hb',add_zero] at e
    exact ha ((X.paired h h').mp e)
  have hki := (mul_eq_zero.mp (X.diag k i hik.symm)).resolve_right (left_ne_zero_of_mul hh)
  rw [hki,mul_zero,add_zero] at f
  rcases mul_eq_zero.mp (X.diag j i h'.1) with ha|hb
  · rw [ha,zero_add] at f
    exact (h'.2.resolve_left (not_not.mpr ha)) f
  have ha := h.2.resolve_right (not_not.mpr hb)
  have hb' := (mul_eq_zero.mp (X.diag i j h.1)).resolve_left ha
  rw [hb',add_zero] at f
  exact ha ((X.paired h h').mpr f)

lemma chain (h : X.lt i j) (g : X.lt j k) (hik : i ≠ k) :
    X.b i j ≠ 0 ∧ X.a j k ≠ 0 ∧ X.lt i k := by
  have hb : X.b i j ≠ 0 := by
    intro z
    have e := X.eqn i j k h.1 hik g.1
    have ha := h.2.resolve_right (not_not.mpr z)
    have hn : X.a k j ≠ 0 := by
      intro hn
      rw [z,hn,mul_zero,add_zero,add_zero] at e
      exact ha e
    exact X.no_two h.1.symm hik.symm g ⟨g.1.symm,Or.inl hn⟩
  have ha : X.a j k ≠ 0 := by
    intro z
    have e := X.eqn j k i g.1 h.1.symm hik.symm
    have hu := g.2.resolve_left (not_not.mpr z)
    have hn : X.b j i ≠ 0 := by
      intro hn
      rw [z,hn,zero_mul,zero_add,add_zero] at e
      exact hu e
    exact X.no_two hik g.1 h ⟨h.1.symm,Or.inr hn⟩
  refine ⟨hb,ha,hik,?_⟩
  by_contra! h0
  have e := X.eqn i k j hik h.1 g.1.symm
  rw [h0.1,h0.2,zero_add,zero_add] at e
  exact mul_ne_zero hb ha e

end Data
end Rota.Seven
