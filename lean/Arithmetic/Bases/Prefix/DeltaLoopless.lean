import Arithmetic.Bases.Prefix.DeltaUniversal
import Arithmetic.Bases.Exceptional.RotaTwoRows

/-! Complete the universal aggregate prefix when the remaining labels
    are nonloops in its column contractions. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {n : ℕ} [NeZero n] {M : Matroid α} {B Z X Y : Set α}
  {C : ZMod n → Set α}

lemma Balanced.complete (h : Balanced M C) (hr : M.eRank = ↑n)
    (hc : ∀ i, (C i).Finite) (hX : M.IsBase X) (hY : M.IsBase Y)
    (hl : ∀ i, ∀ x ∈ X ∪ Y, x ∉ M.closure (C i)) :
    ∃ x y : ZMod n → α, BijOn x univ X ∧ BijOn y univ Y ∧
      ∀ i, M.IsBase (C i ∪ {x i,y i}) := by
  classical
  have hf {A : Set α} (hA : M.IsBase A) : A.Finite := by
    rw [← encard_lt_top_iff,hA.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  let P := (hf hX).toFinset
  let Q := (hf hY).toFinset
  let F (i : ZMod n) := (hc i).toFinset
  have hp : (P : Set α) = X := Set.Finite.coe_toFinset _
  have hq : (Q : Set α) = Y := Set.Finite.coe_toFinset _
  have hc' (i) : (F i : Set α) = C i := Set.Finite.coe_toFinset _
  have hp' : M.IsBase (P : Set α) := by rwa [hp]
  have hq' : M.IsBase (Q : Set α) := by rwa [hq]
  have h₁ (i) : M.Indep (F i) := by rw [hc']; exact (h.1 i).1
  have h₂ (i) : (F i).card + 2 = Fintype.card (ZMod n) := by
    rw [← ncard_coe_finset,hc',ZMod.card]
    exact (h.1 i).2
  have h₃ (i) (x) (hx : x ∈ P ∪ Q) : x ∉ M.closure (F i) := by
    rw [hc']
    apply hl
    rwa [← hp,← hq,← Finset.coe_union]
  have h₄ : Rota.TwoRows.RankSum M F (P ∪ Q) := by
    intro S _
    simp_rw [hc']
    exact h.2 S
  have hh := Rota.TwoRows.complete_matroid (by rwa [ZMod.card]) hp' hq' h₁ h₂ h₃ h₄
  simpa only [hp,hq,hc'] using hh

/-- The order of the first n−2 rows is fixed before the last two
    bases are given. Any bases avoiding its column closures work. -/
theorem loopless_prefix (hr : M.eRank = ↑n) (h₅ : 5 ≤ n)
    (hB : M.IsBase B) (hZ : M.IsBase Z) :
    ∃ (P : Fin (n-3) → ZMod n → α) (z : ZMod n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn z univ Z ∧
      ∀ X Y, M.IsBase X → M.IsBase Y →
      (∀ i, ∀ x ∈ X ∪ Y, x ∉ M.closure (prefixSet P z i)) →
      ∃ x y : ZMod n → α, BijOn x univ X ∧ BijOn y univ Y ∧
        ∀ i, M.IsBase (prefixSet P z i ∪ {x i,y i}) := by
  obtain ⟨P,z,hp,hz,h⟩ := balanced_prefix hr h₅ hB hZ
  exact ⟨P,z,hp,hz,fun _ _ ↦ h.complete hr (prefix_finite P z)⟩

end Rota.Delta
