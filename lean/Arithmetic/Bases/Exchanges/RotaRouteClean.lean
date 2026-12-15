import Arithmetic.Bases.Exchanges.RotaRouteDistinct

/-!
# Initial layout without repeated points in any column
-/
noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {W : Set α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

variable [Fintype ι]

variable [Fintype α]

theorem Data.exists_clean (h : Data M c p P n d μ W) (hX : Layout c X)
    (hf : ∀ j, M.Indep {x | ∃ i, P i j ∧ X i j = x}) :
    ∃ Y, Layout c Y ∧ Clean p Y ∧ fixes X P Y := by
  let C := Finset.univ.filter (fun Y => Layout c Y ∧ fixes X P Y)
  have he : X ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX,fun _ _ _ => rfl⟩
  obtain ⟨Y,hy,hmax⟩ := Finset.exists_max_image C (diversity p) ⟨X,he⟩
  obtain ⟨hY,hfix⟩ := (Finset.mem_filter.mp hy).2
  have forced {l i r : ι} (hr : r ≠ i) (hp : p (Y r l) = p (Y i l)) : P i l := by
    by_contra hn
    obtain ⟨Z,hZ,hz,hlt⟩ := h.raise_diversity hY hr hp hn
    exact hlt.not_ge (hmax Z (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hZ,fixes_chain hfix hz⟩))
  refine ⟨Y,hY,?_,hfix⟩
  intro l r i hp
  by_contra hr
  have h₁ := forced hr hp
  have h₂ := forced (Ne.symm hr) hp.symm
  have he : p (X r l) = p (X i l) := by rw [← hfix _ _ h₁,← hfix _ _ h₂]; exact hp
  have hne : X i l ≠ X r l := fun eq => hr (layout_inj hX l eq.symm)
  apply (hf l).notMem_closure_diff_of_mem (show X r l ∈ _ from ⟨r,h₂,rfl⟩)
  exact h.closure_alias he ⟨⟨i,h₁,rfl⟩,hne⟩

end Rota.Girth.Route
