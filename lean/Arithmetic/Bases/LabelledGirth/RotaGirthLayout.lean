import Arithmetic.Bases.Arrays.RotaLift
import Arithmetic.Bases.LabelledGirth.RotaGirthRank

/-!
# Assembling local injections into the complete array

A row may carry a prescribed subrow. Neither the labels nor the column
indices in that subrow have to come with an enumeration.
-/
noncomputable section
namespace Rota.Girth
open Matroid
variable {α ι : Type*} [Fintype α] [Fintype ι] {c : α → ι}

theorem layout_prescribed {D : ι → Set α}
    (hrow : ∀ i, (fiber c i).ncard = Fintype.card ι)
    (hD : ∀ i, D i ⊆ fiber c i)
    (g : ∀ i, D i → ι) (hg : ∀ i, Function.Injective (g i)) :
    ∃ A, Layout c A ∧ ∀ (i : ι) (x : D i), A i (g i x) = x.val := by
  classical
  let f (i : ι) (x : D i) : fiber c i := ⟨x, hD i x.property⟩
  have h (i : ι) : ∃ e : (fiber c i) ≃ ι, ∀ x : D i, e (f i x) = g i x := by
    apply complete_row _ _ _ _ (hg i)
    · rw [← hrow i,Set.ncard_eq_toFinset_card',Set.toFinset_card]
    · intro x y h
      exact Subtype.ext (congrArg (fun z : fiber c i => z.val) h)
  choose e he using h
  let A (i j : ι) : α := ((e i).symm j).val
  have hA (i j : ι) : c (A i j) = i := ((e i).symm j).property
  refine ⟨A,⟨⟨?_,?_⟩,hA⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change A i j = A i' j' at h
    have hi := (hA i j).symm.trans ((congrArg c h).trans (hA i' j'))
    subst i'
    have hj := (e i).symm.injective (show (e i).symm j = (e i).symm j' from Subtype.ext h)
    rw [hj]
  · intro x
    let z : fiber c (c x) := ⟨x,rfl⟩
    exact ⟨(c x,e (c x) z),congrArg Subtype.val ((e (c x)).symm_apply_apply z)⟩
  · intro i x
    rw [← he i x]
    exact congrArg Subtype.val ((e i).symm_apply_apply _)

omit [Fintype α] in
theorem base_sizes {M : Matroid α} {n : ℕ} (hM : M.E = Set.univ)
    (hM' : rk M Set.univ = n) {S : Set α} (h : M.IsBase S) : S.ncard = n := by
  rw [← rk_of_indep h.indep, ← hM', ← hM, ← h.closure_eq, rk_closure]

end Rota.Girth
