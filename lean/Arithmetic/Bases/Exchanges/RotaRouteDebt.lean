import Arithmetic.Bases.Exchanges.RotaRouteData

/-!
# Paying for a donor which loses rank

It suffices that the donor retains a representative of each old point
except the offered one. This allows a point to change rows inside the
donor, so long as no more than two row entries change.
-/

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

lemma drop (hcov : p '' rest X l i ⊆ p '' col Z l)
    (hd : rk M (col Z l) < rk M (col X l)) :
    rk M (col Z l)+1 = rk M (col X l) ∧ ¬ active M X l i ∧
      ¬ M.IsBase (col Z l) ∧ M.closure (col Z l) = face M X l i := by
  have hsub := h.closure_sub hcov
  have hle : rk M (rest X l i) ≤ rk M (col Z l) := by
    simpa only [rk_closure] using rk_mono M hsub
  have hi : ¬ active M X l i := by
    intro he
    have hr : rk M (col X l) = rk M (rest X l i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem he)
    omega
  have hinc : rk M (col X l) = rk M (rest X l i) + 1 :=
    (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_out (h.every _) hi)
  refine ⟨by omega,hi,?_,?_⟩
  · intro hb
    have htop : rk M (col Z l) = rk M Set.univ := by
      rw [← rk_closure M (col Z l),hb.closure_eq,h.ground]
    exact hd.not_ge ((rk_mono M (Set.subset_univ _)).trans_eq htop.symm)
  · refine Set.Subset.antisymm ?_ hsub
    by_contra hn
    have hs := rk_strict_of_closed h.ground (closed_closure _ _) ⟨hsub,hn⟩
    rw [rk_closure,rk_closure] at hs
    omega

lemma entry (hX : Layout c X) (hc : Clean p X)
    (hkeep : ∀ k, k ≠ i → k ≠ s → Z k l = X k l)
    (hcov : p '' rest X l i ⊆ p '' col Z l)
    (hi : ¬ active M X l i) (hspan : M.closure (col Z l) = face M X l i) :
    Four.Entry M X Z l i s := by
  refine ⟨hkeep,?_⟩
  intro k hki hks hk
  have he := hkeep k hki hks
  let U := rest X l i \ {X k l}
  have h₁ : U ⊆ rest X l k := fun _ hx ↦ ⟨(rest_sub _ _ _) hx.1,hx.2⟩
  have h₂ : insert (X k l) U = rest X l i := by
    ext x
    by_cases hx : x = X k l
    · subst x
      simp [mem_rest hX hki]
    simp [U,hx]
  have h₃ : U ⊆ face M Z l k := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := hcov ⟨x,hx.1,rfl⟩
    have hne : y ≠ Z k l := by
      intro hbad
      rw [hbad,he] at hp
      exact hx.2 (hc.injOn l (rest_sub _ _ _ hx.1) (mem_col _ _ _) hp.symm)
    exact h.closure_alias hp.symm (show y ∈ rest Z l k from ⟨hy,hne⟩)
  have hcl : M.closure (face M Z l k) = face M Z l k := M.closure_closure _
  have hko : X k l ∉ M.closure (face M Z l k) := by rw [hcl,← he]; exact hk
  have hku : X k l ∉ M.closure U := fun hm ↦ hko (M.closure_mono h₃ hm)
  constructor
  · intro hm
    have hself : Apart X X l i := fun _ _ ↦ rfl
    unfold active at hm
    rw [hself.other_face hX hX hki] at hm
    have hz := Matroid.mem_closure_insert hku hm
    rw [h₂] at hz
    exact hi hz
  · have hh := cross_inter h.ground h₃ hko
    rw [h₂,hcl] at hh
    have hsub : face M Z l k ⊆ M.closure (rest X l i) := by
      exact (M.closure_mono (rest_sub _ _ _)).trans hspan.subset
    exact (Set.subset_inter hsub Set.Subset.rfl).trans (hh.trans (M.closure_mono h₁))

lemma debt (hX : Layout c X) (hc : Clean p X) (hp : ¬ P i l)
    (ho : ∀ k, Y k l = X k l)
    (hkeep : ∀ k, k ≠ i → k ≠ s → Z k l = Y k l)
    (hcov : p '' rest Y l i ⊆ p '' col Z l) : Four.Debt M P X Y Z l i s := by
  refine ⟨?_⟩
  intro hd
  rw [same_col ho] at hd
  rw [rest,same_col ho,ho] at hcov
  obtain ⟨he,hi,hb,hs⟩ := h.drop (i := i) (X := X) hcov hd
  rw [same_col ho]
  exact ⟨he,hb,h.entry hX hc (fun k hki hks ↦ (hkeep k hki hks).trans (ho k))
    hcov hi hs,⟨hp,hi⟩,hs.subset⟩

end Data

end Rota.Girth.Route
