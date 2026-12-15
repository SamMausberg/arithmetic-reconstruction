import Arithmetic.Bases.Binary.RotaBinaryTight

/-!
# Complementary tight obstructions

If two nonsplit systems cannot pin the same bit, their proper tight subsets
choose opposite sides in every position. The rank partition lemma distributes
the inside requests, and the spanning pairs complete the outside requests.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R S : Rank (Side ι)} {I J : Finset ι}
variable {u w : Word ι} {i : ι}

/-- A common feasible word exists. -/
def Common (R S : Rank (Side ι)) (I : Finset ι) : Prop := ∃ w, Feas R I w ∧ Feas S I w

theorem Common.swap (h : Common R S I) : Common S R I := by
  obtain ⟨w, hr, hs⟩ := h
  exact ⟨w, hs, hr⟩

/-- An independent set of inside choices filling their entire available rank
allows all remaining requests to use their outside choices. -/
theorem Valid.complete_outside (hv : Valid R I) (hJ : J ⊆ I)
    (hin : Feas R J u) (hfill : R (sel I u) ≤ J.card)
    (he : ∀ i ∈ I, w i = u i ↔ i ∈ J) : Feas R I w := by
  rw [feas_iff]
  intro K hk
  by_cases hK : K ⊆ J
  · have heq : ∀ i ∈ K, w i = u i := fun i hi ↦ (he i (hk hi)).mpr (hK hi)
    rw [sel_congr heq]
    exact (hin.subset hK).le
  obtain ⟨i, hi, hnj⟩ := not_subset.mp hK
  have hwi := opp_match_iff.mpr ((he i (hk hi)).not.mpr hnj)
  have hp : pair i ⊆ sel I u ∪ sel K w := by
    rw [pair_eq i (u i)]
    refine insert_subset (mem_union.mpr (.inl (mem_sel.mpr ⟨hk hi, rfl⟩))) ?_
    exact singleton_subset_iff.mpr (mem_union.mpr (.inr (mem_sel.mpr ⟨hi, hwi⟩)))
  have hpair := R.mono hp
  rw [hv.joint i (hk hi)] at hpair
  have hs : sel (K ∩ J) u ⊆ sel I u ∩ sel K w := by
    apply subset_inter (sel_mono _ (inter_subset_right.trans hJ))
    have heq : ∀ i ∈ K ∩ J, w i = u i := fun i hi ↦
      (he i (hk (mem_inter.mp hi).1)).mpr (mem_inter.mp hi).2
    rw [← sel_congr heq]
    exact sel_mono _ inter_subset_left
  have hi' := (hin.subset (show K ∩ J ⊆ J from inter_subset_right)).le
  have hi'' : (K ∩ J).card ≤ R (sel I u ∩ sel K w) := hi'.trans (R.mono hs)
  have := card_union_add_card_inter K J
  have := card_le_card (union_subset hk hJ)
  have := R.sub (sel I u) (sel K w)
  omega

theorem common_of_opposite (hR : Valid R I) (hS : Valid S I)
    (bR : Balanced R I) (bS : Balanced S I)
    (hx : Barrier R I (sel I u)) (hy : Barrier S I (sel I (opposite u))) :
    Common R S I := by
  have hcap : ∀ J ⊆ I, J.card ≤ R.onWord u J + S.onWord (opposite u) J := by
    intro J hJ
    have hl := bR _ ((sel_subset J u).trans (offered_mono hJ))
    have hr := bS _ ((sel_subset J (opposite u)).trans (offered_mono hJ))
    rw [card_sel] at hl hr
    rw [Rank.onWord_apply, Rank.onWord_apply]
    omega
  obtain ⟨f, hleft, hright⟩ := Rank.partition_two hcap
  have hf := Rank.onWord_indep.mp hleft
  have hg := Rank.onWord_indep.mp hright
  have hs := bool_cells I f
  have he := hx.tight
  have he' := hy.tight
  rw [card_sel] at he he'
  have hlo := hf.le.trans (R.mono (sel_mono u (show Rank.cell I f true ⊆ I from filter_subset _ _)))
  have hhi := hg.le.trans (S.mono (sel_mono (opposite u)
    (show Rank.cell I f false ⊆ I from filter_subset _ _)))
  let w := fun i ↦ if f i then u i else opposite u i
  refine ⟨w, hR.complete_outside (filter_subset _ _) hf ?_ ?_,
    hS.complete_outside (filter_subset _ _) hg ?_ ?_⟩
  · change R (sel I u) ≤ (Rank.cell I f true).card
    omega
  · intro i hi
    change w i = u i ↔ i ∈ Rank.cell I f true
    cases h : f i <;> simp [w, h, hi]
  · change S (sel I (opposite u)) ≤ (Rank.cell I f false).card
    omega
  · intro i hi
    change w i = opposite u i ↔ i ∈ Rank.cell I f false
    cases h : f i <;> simp [w, h, hi]

/-- The nonsplit case reduces to a common pin or is solved directly. -/
theorem common_or_pin (hR : Valid R I) (hS : Valid S I)
    (bR : Balanced R I) (bS : Balanced S I) (hp : 0 < I.card)
    (nr : ¬ ∃ u, SplitAt R I u) (ns : ¬ ∃ v, SplitAt S I v) :
    Common R S I ∨ ∃ (i : ι) (hi : i ∈ I) (b : Bool),
      Balanced (R.pin (i,b) (bR.pos hi b)) (I.erase i) ∧
      Balanced (S.pin (i,b) (bS.pos hi b)) (I.erase i) := by
  obtain ⟨X, hX, hmX⟩ := greatest_barrier hR bR hp nr
  obtain ⟨Y, hY, hmY⟩ := greatest_barrier hS bS hp ns
  by_cases hcover : offered I ⊆ X ∪ Y
  · obtain ⟨u, rfl, rfl⟩ := hX.selectors hY hR hS hcover
    exact .inl (common_of_opposite hR hS bR bS hX hY)
  obtain ⟨⟨i,b⟩, hi, hn⟩ := not_subset.mp hcover
  have hiI := mem_offered.mp hi
  exact .inr ⟨i, hiI, b, bR.pin hiI (fun A hA hh ↦ hn (mem_union.mpr (.inl (hmX A hA hh)))),
    bS.pin hiI (fun A hA hh ↦ hn (mem_union.mpr (.inr (hmY A hA hh))))⟩

end Rota.Binary
