import Arithmetic.Bases.Exchanges.RotaRouteDebt
import Arithmetic.Bases.Exchanges.RotaRouteHelper

/-! # Executing an unmarked request -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι]
namespace Data
variable (h : Data M c p P n d μ W)
include h

lemma leaf (hX : Layout c X) (hc : Clean p X) (hwc : Guard M P W X) (hs : S.ncard ≤ n/100)
    (hj : j ∈ S) (hd : ¬ M.IsBase (col X j)) (ht : ∀ k ∈ T, ¬ active M X j k)
    (hg : Aim M X j T H) (hl : Four.thin n H) :
    ∃ U, Safe c P S {j} X U ∧ Clean p U ∧ Four.Win4 M X U j T := by
  rcases hg with he|⟨k,hk,hk'⟩
  · obtain ⟨U,hU,hu,hq⟩ := h.repair hX hc hwc hs hd
      ((Nat.mul_le_mul_left 4 (Set.ncard_le_ncard he)).trans_lt hl)
    exact ⟨U,hU,hu,Or.inl hq,fun e ↦ (hq.ne e).elim⟩
  obtain ⟨i,l,hlS,hne,hp,hp',hi,ho,hf,hy⟩ := h.flex_helper hX hc hwc hs hd
    ((Nat.mul_le_mul_left 4 (Set.ncard_le_ncard hk')).trans_lt hl)
  let Y := turn X i j l
  have hY : Layout c Y := turn_layout hX i j l
  have hsafe : Safe c P S {j} X Y := by
    refine ⟨hY,turn_fixes (fun _ _ _ ↦ rfl) hp hp',?_⟩
    intro r hr hrj _
    exact turn_other hrj (fun e ↦ hlS (e ▸ hr))
  have hgain : Gain M X Y j T := h.gain hX hY (i := i) (fun _ hn ↦ turn_row hn) hi
    (Or.inr ⟨k,hk,Set.Subset.rfl⟩ : Aim M X j T (face M X j k))
    (by rw [show Y i j = X i l from turn_left _ _ _ _]; exact ho)
  have hscore : score M Y + rk M (col X j) + rk M (col X l) =
      score M X + rk M (col Y j) + rk M (col Y l) := score_turn _ _ i hne.symm
  have hpay : ∃ U, Safe c P S {j} X U ∧ Clean p U ∧ (∀ r, U r j = Y r j) ∧
      score M X + rk M (col Y j) ≤ score M U + rk M (col X j) := by
    rcases lt_or_ge (rk M (col Y l)) (rk M (col X l)) with hlt|hle
    · have hc' : p '' rest X l i ⊆ p '' col Y l := by
        rw [show col Y l = insert (X i j) (rest X l i) from turn_col_right hX _ _ _]
        exact Set.image_mono (Set.subset_insert _ _)
      obtain ⟨hd',ha,hb,hspan⟩ := h.drop hc' hlt
      obtain ⟨U,hU,hu,hq⟩ := h.repair hY hy (hwc.update hX hY hsafe.fixed) hs hb
        (by rw [hspan]; exact hf.resolve_left ha)
      have hv : Safe c P S {j} X U := by
        refine ⟨hU.layout,fixes_chain hsafe.fixed hU.fixed,?_⟩
        intro r hr hrj t
        have hrl : r ∉ ({l} : Set ι) := fun he ↦ hlS ((show r = l from he) ▸ hr)
        exact (hU.keep r hr hrl t).trans (hsafe.keep r hr hrj t)
      exact ⟨U,hv,hu,hU.keep j hj hne.symm,by omega⟩
    · exact ⟨Y,hsafe,hy,fun _ ↦ rfl,by omega⟩
  obtain ⟨U,hU,hu,he,hq⟩ := hpay
  refine ⟨U,hU,hu,hgain.win he hq,?_⟩
  intro _ r hr
  have hn : r ≠ i := fun e ↦ ht r hr (e.symm ▸ hi)
  exact (he r).trans (turn_row hn)

end Data

end Rota.Girth.Route
