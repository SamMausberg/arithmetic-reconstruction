import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Optimal simultaneous pole profiles

A column at T can be used precisely on subsets of T. Polynomial scaling
selects one of the available column heights at T, or zero. This file proves
that the distinct essential prices form the least simultaneous stock,
including a lower bound when a presentation pays repeatedly for a column.
The Smith calculation identifying the available heights is on paper.
-/

namespace Price15
open Finset
open scoped Classical
noncomputable section

variable {I H : Type*} [Fintype I] [Fintype H]

def Essential (g : Finset I → ℕ) (T : Finset I) : Prop :=
  0 < g T ∧ ∀ U, T < U → g U < g T

def columns (f : H → Finset I → ℕ) (T : Finset I) : Finset ℕ :=
  (univ.filter fun h => Essential (f h) T).image (fun h => f h T)

def Realizes (f : H → Finset I → ℕ) (C : Finset I → Finset ℕ) : Prop :=
  ∃ w : H → Finset I → ℕ,
    (∀ h T, w h T = 0 ∨ w h T ∈ C T) ∧
    ∀ h S, f h S = (univ.filter fun T => S ⊆ T).sup (w h)

theorem necessary {f : H → Finset I → ℕ} {C : Finset I → Finset ℕ}
    (rep : Realizes f C) (T : Finset I) : columns f T ⊆ C T := by
  obtain ⟨w, hw, eq⟩ := rep
  intro x hx
  obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
  obtain ⟨pos, drop⟩ := (mem_filter.mp hh).2
  let A := univ.filter (fun U : Finset I => T ⊆ U)
  have ins : T ∈ A := mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl⟩
  obtain ⟨U, hu, he⟩ := exists_mem_eq_sup A ⟨T, ins⟩ (w h)
  have level : f h T = w h U := (eq h T).trans he
  have bound : w h U ≤ f h U := by
    rw [eq h U]
    exact le_sup (mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl⟩)
  have same : T = U := eq_of_le_of_not_lt (mem_filter.mp hu).2 (fun lt =>
    (drop U lt).not_ge (level.le.trans bound))
  subst U
  rw [level]
  exact (hw h T).resolve_left (level ▸ pos.ne')

theorem sufficient {f : H → Finset I → ℕ} (hf : ∀ h, Antitone (f h))
    {C : Finset I → Finset ℕ} (inc : ∀ T, columns f T ⊆ C T) : Realizes f C := by
  let w : H → Finset I → ℕ := fun h T => if Essential (f h) T then f h T else 0
  refine ⟨w, ?_, ?_⟩
  · intro h T
    by_cases e : Essential (f h) T
    · right
      rw [show w h T = f h T from if_pos e]
      exact inc T (mem_image.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, e⟩, rfl⟩)
    · exact Or.inl (if_neg e)
  intro h S
  apply le_antisymm
  · by_cases pos : 0 < f h S
    · let A := univ.filter fun T => S ⊆ T ∧ f h T = f h S
      have hs : S ∈ A := mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl, rfl⟩
      obtain ⟨T, ht, large⟩ := exists_max_image A card ⟨S, hs⟩
      obtain ⟨st, same⟩ := (mem_filter.mp ht).2
      have e : Essential (f h) T := by
        refine ⟨same.symm ▸ pos, ?_⟩
        intro U lt
        apply lt_of_le_of_ne (hf h lt.le)
        intro he
        have hu : U ∈ A := mem_filter.mpr ⟨mem_univ _, st.trans lt.le, he.trans same⟩
        exact (card_lt_card lt).not_ge (large U hu)
      have atT : f h S = w h T := same.symm.trans (if_pos e).symm
      exact atT.le.trans (le_sup (mem_filter.mpr ⟨mem_univ _, st⟩))
    · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)
  · apply Finset.sup_le
    intro T ht
    by_cases e : Essential (f h) T
    · simpa [w, e] using hf h (show S ≤ T from (mem_filter.mp ht).2)
    · simp [w, e]

theorem exact_stock {f : H → Finset I → ℕ} (hf : ∀ h, Antitone (f h))
    (C : Finset I → Finset ℕ) :
    Realizes f C ↔ ∀ T, columns f T ⊆ C T :=
  ⟨necessary, sufficient hf⟩

theorem optimal {f : H → Finset I → ℕ} (hf : ∀ h, Antitone (f h)) :
    Realizes f (columns f) :=
  sufficient hf fun _ => Finset.Subset.rfl

theorem least_order {f : H → Finset I → ℕ} {J : Type*} [Fintype J]
    (height : Finset I → J → ℕ)
    (rep : Realizes f (fun T => univ.image (height T))) :
    (∑ T, ∑ c ∈ columns f T, c) ≤ ∑ T, ∑ j, height T j := by
  apply Finset.sum_le_sum
  intro T _
  calc
    _ ≤ ∑ c ∈ univ.image (height T), c :=
      sum_le_sum_of_subset (necessary rep T)
    _ ≤ _ := sum_image_le_of_nonneg (f := fun j => j) (fun _ _ => Nat.zero_le _)

end
end Price15
