import Arithmetic.Bases.LabelledGirth.RotaGirthReachRows

/-!
# Local witnesses for the propagation argument

Starting with a rank-maximizing placement we record the positions
discoverable by a bounded sequence of changes. All marked rows are
inflexible in the original column, so at most nine times the girth
deficit are marked in any one column, regardless of the depth.
-/

noncomputable section
namespace Rota.Girth

open Pivot

theorem reachLocal (α ι : Type*) [Fintype α] [Fintype ι] : ReachLocal α ι := by
  intro n d T M c A P hd _ hbig hroom _ hι hα hM hr hg hA hp hno
  have hs : Large M P n d := by
    refine ⟨⟨hd, le_rfl, ?_, ?_⟩, hι, hM, hr, hg, hp⟩ <;> omega
  obtain ⟨X,hX⟩ := exists_best M P hA
  obtain ⟨j,hj⟩ : ∃ j, ¬ M.IsBase (col X j) := by
    by_contra! hb
    exact hno ⟨X,hX.layout,hb⟩
  have h : Frame M c P X n d T := ⟨hs,hα,hX.layout,hroom⟩
  refine ⟨⟨X,hX.layout,hX.fixed,j,h.seen,h.height,
    fun t _ ↦ h.seen_bound t,?_,fun _ ht _ _ hi ↦ h.step ht hi⟩⟩
  intro t ht
  let s := Watch.start h hX hj
  exact ⟨s.H,s.closed,s.rank_lt,s.in_span,h.witness_cover s (Nat.zero_le _) ht
    (fun _ he ↦ False.elim (he rfl))⟩

end Rota.Girth
