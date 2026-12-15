import Arithmetic.Bases.Exchanges.RotaRouteChoices
import Arithmetic.Bases.Exchanges.RotaRouteData

/-!
# Retaining all projected points except a designated one

A direct change and the two-row change in a long route both have this
property. The new point in either change is absent from the old column.
-/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

structure Bump (p : α → β) (Y Z : ι → ι → α) (l i s : ι) : Prop where
  clean : Function.Injective (fun k ↦ p (Z k l))
  keep : ∀ k, k ≠ i → k ≠ s → Z k l = Y k l
  cover : p '' rest Y l i ⊆ p '' col Z l

namespace Bump

lemma one (hc : Clean p Y) (h : Apart Y Z l i) (ho : p (Z i l) ∉ seen p Y l)
    (s : ι) : Bump p Y Z l i s := by
  refine ⟨hc.replace h ho,fun k hki _ ↦ h k hki,?_⟩
  apply Set.image_mono
  rintro _ ⟨⟨k,rfl⟩,hne⟩
  have hki : k ≠ i := fun e ↦ hne (congrArg (fun t ↦ Y t l) e)
  exact ⟨k,h k hki⟩

lemma two (hc : Clean p Y)
    (hkeep : ∀ k, k ≠ i → k ≠ s → Z k l = Y k l)
    (he : p (Z i l) = p (Y s l)) (ho : p (Z s l) ∉ seen p Y l) :
    Bump p Y Z l i s := by
  have hf (k : ι) (hks : k ≠ s) :
      p (Z k l) = p (Y (Equiv.swap i s k) l) := by
    by_cases hki : k = i
    · subst k
      simpa using he
    rw [Equiv.swap_apply_of_ne_of_ne hki hks,hkeep _ hki hks]
  refine ⟨?_,hkeep,?_⟩
  · intro a b hab
    change p (Z a l) = p (Z b l) at hab
    by_cases ha : a = s
    · subst a
      by_contra hn
      exact ho ⟨_,(hf b (Ne.symm hn)).symm.trans hab.symm⟩
    by_cases hb : b = s
    · subst b
      exact (ho ⟨_,(hf a ha).symm.trans hab⟩).elim
    exact (Equiv.swap i s).injective (hc l ((hf _ ha).symm.trans (hab.trans (hf _ hb))))
  · rintro _ ⟨_,⟨⟨k,rfl⟩,hne⟩,rfl⟩
    have hki : k ≠ i := fun e ↦ hne (congrArg (fun t ↦ Y t l) e)
    by_cases hks : k = s
    · subst k
      exact ⟨_,mem_col Z i l,he⟩
    exact ⟨_,mem_col Z k l,congrArg p (hkeep k hki hks)⟩

end Bump

def rotate (Y : ι → ι → α) (i j l m : ι) : ι → ι → α :=
  turn (turn Y i j l) i l m

lemma rotate_layout (hY : Layout c Y) (i j l m : ι) : Layout c (rotate Y i j l m) :=
  turn_layout (turn_layout hY _ _ _) _ _ _

lemma rotate_fixes (Y : ι → ι → α) (hj : ¬ P i j) (hl : ¬ P i l) (hm : ¬ P i m) :
    fixes Y P (rotate Y i j l m) :=
  turn_fixes (turn_fixes (fun _ _ _ ↦ rfl) hj hl) hl hm

lemma rotate_other (hj : k ≠ j) (hl : k ≠ l) (hm : k ≠ m) :
    rotate Y i j l m r k = Y r k :=
  (turn_other hl hm).trans (turn_other hj hl)

lemma rotate_apart (Y : ι → ι → α) (i j l m k : ι) : Apart Y (rotate Y i j l m) k i :=
  fun _ hr ↦ (turn_row hr).trans (turn_row hr)

lemma rotate_first (Y : ι → ι → α) (i : ι) (hl : l ≠ j) (hm : m ≠ j) :
    rotate Y i j l m i j = Y i l :=
  (turn_other hl.symm hm.symm).trans (turn_left _ _ _ _)

lemma rotate_second (Y : ι → ι → α) (i : ι) (hj : m ≠ j) (hl : m ≠ l) :
    rotate Y i j l m i l = Y i m :=
  (turn_left _ _ _ _).trans (turn_other hj hl)

lemma rotate_third (Y : ι → ι → α) (i j l m : ι) :
    rotate Y i j l m i m = Y i j :=
  (turn_right _ _ _ _).trans (turn_right _ _ _ _)

end Rota.Girth.Route
