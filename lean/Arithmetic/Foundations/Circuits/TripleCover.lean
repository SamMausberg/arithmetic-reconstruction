import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity

/-! The one-part exactness reduction for triple selections. The chosen
triples are indexed by the first part, which has already been covered
exactly once. The other two parts are copies of the same finite type. -/
namespace TripleCover
variable {V : Type*} [Fintype V] [DecidableEq V]

def degree (f : V → V) (v : V) := (Finset.univ.filter (fun i => f i = v)).card

theorem odd_cover (f : V → V) :
    (∀ v, Odd (degree f v)) ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Finite.surjective_iff_bijective).mp
    intro v
    obtain ⟨k,hk⟩ := h v
    have pos : 0 < degree f v := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · intro h v
    obtain ⟨i,hi⟩ := h.2 v
    have eq : (Finset.univ.filter (fun j => f j = v)) = {i} := by
      ext j
      simp [← hi,h.1.eq_iff]
    exact ⟨0,by simp [degree,eq]⟩

theorem triple_equivalence (allow : V → V → V → Prop) :
    (∃ f g : V → V, (∀ i, allow i (f i) (g i)) ∧
        (∀ v, Odd (degree f v)) ∧ (∀ v, Odd (degree g v))) ↔
    (∃ f g : V → V, (∀ i, allow i (f i) (g i)) ∧
        Function.Bijective f ∧ Function.Bijective g) := by
  simp only [odd_cover]

end TripleCover
