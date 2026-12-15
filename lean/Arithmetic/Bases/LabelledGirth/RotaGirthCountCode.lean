import Arithmetic.Bases.Arrays.RotaCountBudget

/-! Specialization to hyperplanes containing a high flat. -/
open Finset
open scoped Classical
noncomputable section
namespace Rota.Girth.Count
variable {α : Type*} [Fintype α]
variable {M : Matroid α} {F G Z Q : Set α} {n d p s₀ s N u : ℕ}

private theorem budget_aux (hN : Fintype.card α ≤ N) (hM : M.E = Set.univ)
    (hF : Closed M F) (hsp : Spread M F Z n d p) (hp : 0 < p) (hs : s ≤ p * u)
    (s₀ l : ℕ) (G : Set α) (L : Finset (Set α))
    (hGF : G ⊆ F) (hG : Closed M G) (hr : n - d ≤ rk M G)
    (hl : rk M G + l = rk M F)
    (hc : ∀ H ∈ L, G ⊆ H ∧ H ∈ Candidates M F Z Q s₀ s) :
    L.card ≤ budget N u l := by
  induction l generalizing G L with
  | zero =>
    have he : L = ∅ := by
      apply eq_empty_of_forall_notMem
      intro H hH
      have hGH := rk_mono M (hc H hH).1
      have hHF := (hc H hH).2.2.2.1
      omega
    simp [he]
  | succ l ih =>
    have hstep : ∀ z ∈ F \ G, degree L z ≤ budget N u l := by
      intro z hz
      let G' := M.closure (insert z G)
      have hz' : z ∈ M.E \ M.closure G :=
        ⟨by simp [hM], by rw [show M.closure G = G from hG]; exact hz.2⟩
      have hr' : rk M G' = rk M G + 1 := rk_closure_insert_of_notMem hz'
      refine ih G' (L.filter (z ∈ ·)) ?_ (closed_closure _ _) (by omega) (by omega) ?_
      · exact (M.closure_subset_closure (Set.insert_subset hz.1 hGF)).trans (le_of_eq hF)
      intro H hH
      obtain ⟨hHL, hzH⟩ := mem_filter.mp hH
      obtain ⟨hGH, hcH⟩ := hc H hHL
      exact ⟨(M.closure_subset_closure (Set.insert_subset hzH hGH)).trans
        (le_of_eq hcH.2.1), hcH⟩
    by_cases hsmall : l + 1 ≤ u
    · rw [budget_small hsmall]
      by_cases hl0 : l = 0
      · have hsing : ∀ H ∈ L, H = G := by
          intro H hH
          obtain ⟨hGH, hCH⟩ := hc H hH
          by_contra hne
          have hst := rk_strict_of_closed hM hG
            (show G ⊂ H from ⟨hGH, fun h ↦ hne (Set.Subset.antisymm h hGH)⟩)
          have := hCH.2.2.1
          omega
        have h1 : L.card ≤ 1 :=
          card_le_one.mpr fun H hH H' hH' ↦ (hsing H hH).trans (hsing H' hH').symm
        simpa [hl0] using h1.trans (Nat.le_add_left 1 N)
      have hw : ∀ H ∈ L, 1 ≤ ((F \ G) ∩ H).ncard := by
        intro H hH
        obtain ⟨hGH, hCH⟩ := hc H hH
        have hst : G ⊂ H := by
          refine ⟨hGH, fun h ↦ ?_⟩
          have hle := rk_mono M h
          have := hCH.2.2.1
          omega
        obtain ⟨z, hz, hzn⟩ := Set.exists_of_ssubset hst
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, ⟨hCH.1 hz, hzn⟩, hz⟩
      have hw' := incidence_bound L (F \ G) 1 (budget N u l) hw hstep
      rw [one_mul, budget_small (show l ≤ u by omega)] at hw'
      have hN' : (F \ G).ncard ≤ N + 1 := by
        have := Set.ncard_le_card (F \ G)
        rw [Nat.card_eq_fintype_card] at this
        omega
      rw [pow_succ']
      exact hw'.trans (Nat.mul_le_mul_right _ hN')
    · have hlu : u < l + 1 := by omega
      let U := (F \ G) \ Z
      have hu : p * (l + 1) ≤ U.ncard := by
        rw [show l + 1 = rk M F - rk M G by omega]
        exact hsp G hGF hG hr
      have hw : ∀ H ∈ L, U.ncard - s ≤ (U ∩ H).ncard := by
        intro H hH
        have hsub : U \ H ⊆ (F \ H) \ Z := fun z hz ↦ ⟨⟨hz.1.1.1, hz.2⟩, hz.1.2⟩
        have hle := (Set.ncard_le_ncard hsub).trans (hc H hH).2.2.2.2.2
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_diff] at hle
        rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_inter]
        have := card_sdiff_add_card_inter U.toFinset H.toFinset
        omega
      have hinc := incidence_bound L U (U.ncard - s) (budget N u l) hw
        (fun z hz ↦ hstep z hz.1)
      apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlu)
      rw [budget_step hlu]
      exact average_step hp hs hlu hu hinc

/-- At most `codeSize` hyperplanes of the family can contain a specified flat
of rank at least `n - d`. -/
theorem code_bound (hN : Fintype.card α = n ^ 2) (hM : M.E = Set.univ)
    (hrM : rk M Set.univ = n) (hF : Closed M F) (hsp : Spread M F Z n d p)
    (hp : 0 < p) (hGF : G ⊆ F) (hG : Closed M G) (hr : n - d ≤ rk M G)
    (L : Finset (Set α)) (hc : ∀ H ∈ L, G ⊆ H ∧ H ∈ Candidates M F Z Q s₀ s) :
    L.card ≤ codeSize n p s := by
  let l := rk M F - rk M G
  have hl : rk M G + l = rk M F := Nat.add_sub_of_le (rk_mono M hGF)
  have hbound := budget_aux hN.le hM hF hsp hp (ceiling_bound hp s) s₀ l G L
    hGF hG hr hl hc
  have hle : l ≤ n ^ 2 + 1 := by
    have hle := rk_mono M (Set.subset_univ F)
    have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) n
    omega
  exact hbound.trans (budget_le hle)

end Rota.Girth.Count
