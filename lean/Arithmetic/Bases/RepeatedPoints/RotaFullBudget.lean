import Arithmetic.Bases.RepeatedPoints.RotaFullIncidence

/-! Recursive count starting at an arbitrary flat over the prescribed core. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Full
open Girth Girth.Count

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β}
  {T : ι → Set β} {F V : Set β} {w s N u : ℕ}

theorem cut_recursion (hN : Fintype.card β ≤ N) (hM : M.E = Set.univ)
    (hf : Closed M F) (hT : ∀ i, T i ⊆ F)
    (hsp : ∀ G, Closed M G → G ⊆ F → V ⊆ G → w * (rk M F - rk M G) ≤ loss T G)
    (hw : 0 < w) (hs : s ≤ w * u)
    (l : ℕ) (G : Set β) (L : Finset (Set β)) (hg : Closed M G)
    (hgf : G ⊆ F) (hvg : V ⊆ G) (hl : rk M G + l = rk M F)
    (hc : ∀ H ∈ L, G ⊆ H ∧ H ⊆ F ∧ Closed M H ∧ loss T H ≤ s) :
    L.card ≤ budget N u l := by
  induction l generalizing G L with
  | zero =>
    have he (H) (hh : H ∈ L) : H = G := by
      have hgh := (hc _ hh).1
      by_contra hn
      have h₀ := rk_strict_of_closed hM hg
        (show G ⊂ H from ⟨hgh,fun hhg => hn (Set.Subset.antisymm hhg hgh)⟩)
      have h₁ := rk_mono M (hc _ hh).2.1
      omega
    have hone : L.card ≤ 1 := card_le_one.mpr (fun H h H' h' => (he H h).trans (he H' h').symm)
    simpa [budget] using hone
  | succ l ih =>
    have hstep (z) (hz : z ∈ F \ G) : degree L z ≤ budget N u l := by
      let G' := M.closure (insert z G)
      have hz' : z ∈ M.E \ M.closure G :=
        ⟨by simp [hM], by rw [show M.closure G = G from hg]; exact hz.2⟩
      have hr' : rk M G' = rk M G + 1 := rk_closure_insert_of_notMem hz'
      have hgg : G ⊆ G' :=
        (Set.subset_insert z G).trans (M.subset_closure _ (by rw [hM]; exact Set.subset_univ _))
      refine ih G' (L.filter (z ∈ ·)) (closed_closure _ _) ?_ (hvg.trans hgg) (by omega) ?_
      · exact (M.closure_subset_closure (Set.insert_subset hz.1 hgf)).trans (le_of_eq hf)
      intro H hH
      obtain ⟨hHL,hzH⟩ := mem_filter.mp hH
      obtain ⟨hGH,hf',hH',hu⟩ := hc H hHL
      exact ⟨(M.closure_subset_closure (Set.insert_subset hzH hGH)).trans
        (le_of_eq hH'),hf',hH',hu⟩
    by_cases hsmall : l + 1 ≤ u
    · rw [budget_small (show l ≤ u by omega)] at hstep
      rw [budget_small hsmall,pow_succ']
      exact small_step L F G _ N hN (Nat.one_le_pow _ _ (Nat.succ_pos _))
        (fun H hh => ⟨(hc H hh).1,(hc H hh).2.1⟩) hstep
    have hlu : u < l+1 := by omega
    have hq : w * (l+1) ≤ loss T G := by
      rw [show l+1 = rk M F - rk M G by omega]
      exact hsp G hg hgf hvg
    have hinc := weighted_step T L F G s (budget N u l) hT
      (fun H hh => (hc _ hh).2.2.2) hstep
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlu)
    rw [budget_step hlu]
    exact average_step hw hs hlu hq hinc

theorem count_cuts (hM : M.E = Set.univ) (hf : Closed M F) (hv : V ⊆ F)
    (hT : ∀ i, T i ⊆ F)
    (hsp : ∀ G, Closed M G → G ⊆ F → V ⊆ G → w * (rk M F - rk M G) ≤ loss T G)
    (hw : 0 < w) (hs : s ≤ w * u) :
    {H | Closed M H ∧ H ⊆ F ∧ V ⊆ H ∧ loss T H ≤ s}.ncard ≤
      budget (Fintype.card β) u (rk M F - rk M V) := by
  let G := M.closure V
  have hG := closed_closure M V
  have hgf : G ⊆ F := (M.closure_subset_closure hv).trans (le_of_eq hf)
  have hv' : V ⊆ G := M.subset_closure _ (by rw [hM]; exact Set.subset_univ _)
  rw [Set.ncard_eq_toFinset_card']
  refine cut_recursion le_rfl hM hf hT hsp hw hs _ G _ hG hgf hv' ?_ ?_
  · rw [show rk M G = rk M V from rk_closure M V]
    exact Nat.add_sub_of_le (rk_mono M hv)
  intro H hh
  obtain ⟨hc,hf',hvH,hl⟩ := Set.mem_toFinset.mp hh
  exact ⟨(M.closure_subset_closure hvH).trans (le_of_eq hc),hf',hc,hl⟩

end Rota.Full
