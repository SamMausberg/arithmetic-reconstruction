import Arithmetic.Rank.Rational.KneserSets
import Mathlib.Algebra.Group.Defs

/-!
# A two-variable function determined by intersections

Only the two strip identities are needed. The codomain need not be
a ring. This formulation lets us work on a single subspace of inputs.
-/
namespace RankGap.Kneser
open Finset
variable {α M : Type*} [DecidableEq α] [AddCommGroup M]
  {E A B C D S : Finset α} {m : ℕ}

/-- A second set whose intersection with either of the first sets is S. -/
theorem bridge (hs : S ⊆ A) (hs' : S ⊆ B) (ha : Good E m A) (h : 2*m < E.card)
    (he : (A ∪ B).card ≤ m+1) : ∃ X, Good E m X ∧ A ∩ X = S ∧ B ∩ X = S := by
  have hh : S.card ≤ m := (card_le_card hs).trans_eq ha.2
  have hd : Disjoint S ((A ∪ B) \ S) := disjoint_sdiff
  have hl : ((A ∪ B) \ S).card ≤ m+1 := (card_le_card sdiff_subset).trans he
  obtain ⟨X,hx,hi,hj⟩ := avoid (hs.trans ha.1) hh hd (by omega)
  refine ⟨X,hx,?_,?_⟩
  · refine Subset.antisymm ?_ (subset_inter hs hi)
    intro x he
    obtain ⟨ha',hx'⟩ := mem_inter.mp he
    by_contra hn
    exact disjoint_left.mp hj hx' (mem_sdiff.mpr ⟨mem_union_left _ ha',hn⟩)
  · refine Subset.antisymm ?_ (subset_inter hs' hi)
    intro x he
    obtain ⟨hb',hx'⟩ := mem_inter.mp he
    by_contra hn
    exact disjoint_left.mp hj hx' (mem_sdiff.mpr ⟨mem_union_right _ hb',hn⟩)


structure Balanced (E : Finset α) (m : ℕ) (a : Finset α → M)
    (p : Finset α → Finset α → M) : Prop where
  space : 2*m < E.card
  right : ∀ {A B C}, Good E m A → Good E m B → Good E m C →
    Disjoint A B → C ⊆ A ∪ B → p C A + p C B = a C
  left : ∀ {A B C}, Good E m A → Good E m B → Good E m C →
    Disjoint A B → C ⊆ A ∪ B → p A C + p B C = a C

namespace Balanced
variable {a : Finset α → M} {p : Finset α → Finset α → M}
  (T : Balanced E m a p)
include T

theorem flip : Balanced E m a (fun A B => p B A) := ⟨T.space,T.left,T.right⟩

theorem change_right (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (h : A ∩ B = A ∩ C) : p A B = p A C := by
  have hs : B ∪ C ⊆ E := union_subset hb.1 hc.1
  refine connected (E := B ∪ C) (m:=m) (f := fun X => p A X)
    ⟨subset_union_left,hb.2⟩ ⟨subset_union_right,hc.2⟩
    (R := A ∩ B) inter_subset_right (by rw [h]; exact inter_subset_right) ?_
  intro U V hu hv hU hV he
  have hx : A \ B ⊆ E := sdiff_subset.trans ha.1
  have h₁ : (A \ B).card ≤ m := (card_le_card sdiff_subset).trans_eq ha.2
  have h₂ : Disjoint (A \ B) (U ∪ V) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ht := (union_subset hu.1 hv.1) hx'
    have hu' := mem_sdiff.mp hx
    apply hu'.2
    rcases mem_union.mp ht with hz|hz
    · exact hz
    have hg : x ∈ A ∩ B := by rw [h]; exact mem_inter.mpr ⟨hu'.1,hz⟩
    exact (mem_inter.mp hg).2
  obtain ⟨D,hd,hD,hoff⟩ := avoid hx h₁ h₂ (by have := T.space; omega)
  have hua : A ⊆ U ∪ D := by
    intro x hx
    by_cases hz : x ∈ B
    · exact mem_union_left _ (hU (mem_inter.mpr ⟨hx,hz⟩))
    · exact mem_union_right _ (hD (mem_sdiff.mpr ⟨hx,hz⟩))
  have hva : A ⊆ V ∪ D := by
    intro x hx
    by_cases hz : x ∈ B
    · exact mem_union_left _ (hV (mem_inter.mpr ⟨hx,hz⟩))
    · exact mem_union_right _ (hD (mem_sdiff.mpr ⟨hx,hz⟩))
  have hu' := T.right ⟨hu.1.trans hs,hu.2⟩ hd ha
    (Disjoint.mono_left subset_union_left hoff.symm) hua
  have hv' := T.right ⟨hv.1.trans hs,hv.2⟩ hd ha
    (Disjoint.mono_left subset_union_right hoff.symm) hva
  exact add_right_cancel (hu'.trans hv'.symm)

theorem change_left (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (h : A ∩ B = C ∩ B) : p A B = p C B := by
  exact T.flip.change_right hb ha hc (by rw [inter_comm B A,h,inter_comm])

theorem same (ha : Good E m A) (hb : Good E m B) (hc : Good E m C) (hd : Good E m D)
    (h : A ∩ B = C ∩ D) : p A B = p C D := by
  let S := A ∩ B
  let f := fun X => ∀ Y, Good E m Y → X ∩ Y = S → p A B = p X Y
  have aux (X Y : Finset α) (hx : Good E m X) (hy : Good E m Y)
      (hs : S ⊆ X) (hs' : S ⊆ Y) (he : (X ∪ Y).card ≤ m+1) : f X → f Y := by
    intro hf Z hz hZ
    obtain ⟨U,hu,h₁,h₂⟩ := bridge hs hs' hx T.space he
    exact ((hf U hu h₁).trans (T.change_left hx hu hy (h₁.trans h₂.symm))).trans
      (T.change_right hy hu hz (h₂.trans hZ.symm))
  have hh : f A = f C := by
    have hsc : S ⊆ C := by unfold S; rw [h]; exact inter_subset_left
    apply connected ha hc (R:=S) inter_subset_left hsc
    intro X Y hx hy hs hs' he
    exact propext ⟨aux X Y hx hy hs hs' he,aux Y X hy hx hs' hs (by rwa [union_comm])⟩
  have hf : f A := fun _ hy he => T.change_right ha hb hy he.symm
  exact (hh.mp hf) D hd h.symm

theorem comm (ha : Good E m A) (hb : Good E m B) :
    p A B = p B A := T.same ha hb hb ha (inter_comm A B)


end Balanced
end RankGap.Kneser
