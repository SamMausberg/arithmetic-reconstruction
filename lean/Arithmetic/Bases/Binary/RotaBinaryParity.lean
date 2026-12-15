import Arithmetic.Bases.Binary.RotaBinaryInside

/-!
# Intersections of two middle spheres

Split the positions into agreements and disagreements of the centres. A common
middle word exists exactly when the latter set has even size. Odd distance
still allows a middle word in one sphere one step outside the other sphere.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι : Type*} [DecidableEq ι] {R S : Rank (Side ι)} {I : Finset ι}
variable {u v w : Word ι} {h : ℕ}

def agreements (I : Finset ι) (u v : Word ι) : Finset ι := I.filter (fun i ↦ v i = u i)
def misses (I : Finset ι) (u v : Word ι) : Finset ι := I.filter (fun i ↦ v i ≠ u i)
def OddGap (I : Finset ι) (u v : Word ι) : Prop := (misses I u v).card % 2 = 1

omit [DecidableEq ι] in
theorem OddGap.swap (hgap : OddGap I u v) : OddGap I v u := by
  simpa [OddGap, misses, ne_comm] using hgap

omit [DecidableEq ι] in
theorem match_miss (I : Finset ι) (u v : Word ι) :
    (agreements I u v).card + (misses I u v).card = I.card :=
  filter_card_add_filter_neg_card_eq_card _

omit [DecidableEq ι] in
theorem score_split (I : Finset ι) (u v w : Word ι) :
    score I u w = score (agreements I u v) u w + score (misses I u v) u w ∧
    score I v w = score (agreements I u v) u w + score (misses I u v) (opposite u) w := by
  have aux : ∀ z, score I z w =
      score (agreements I u v) z w + score (misses I u v) z w := by
    intro z
    simp only [score, card_filter, agreements, misses]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  refine ⟨aux u, ?_⟩
  rw [aux v]
  have ha := score_congr (I := agreements I u v) (w := v) (v := u) w
    (fun _ hi ↦ (mem_filter.mp hi).2)
  have hd := score_congr (I := misses I u v) (w := v) (v := opposite u) w
    (fun _ hi ↦ opp_match_iff.mpr (mem_filter.mp hi).2)
  rw [score_comm _ v, score_comm (misses _ _ _) v, ha, hd, score_comm _ w u,
    score_comm _ w (opposite u)]

omit [DecidableEq ι] in
theorem OddGap.ne_scores (hgap : OddGap I u v) (w : Word ι) : score I u w ≠ score I v w := by
  obtain ⟨ha, hd⟩ := score_split I u v w
  have := score_add_opposite (misses I u v) u w
  unfold OddGap at hgap
  omega

theorem scores_exist {x y : ℕ} (hx : x ≤ (agreements I u v).card)
    (hy : y ≤ (misses I u v).card) :
    ∃ w, score I u w = x + y ∧ score I v w + y = x + (misses I u v).card := by
  obtain ⟨P, hP, rfl⟩ := exists_subset_card_eq hx
  obtain ⟨Q, hQ, rfl⟩ := exists_subset_card_eq hy
  let w := fun i ↦ if i ∈ P ∪ Q then u i else opposite u i
  have hw (i) : w i = u i ↔ i ∈ P ∪ Q := by
    by_cases h : i ∈ P ∪ Q
    · exact iff_of_true (if_pos h) h
    · exact iff_of_false (by simp only [w, if_neg h]; simp) h
  have ha : score (agreements I u v) u w = P.card := by
    apply congrArg Finset.card
    ext i
    rw [mem_filter, hw i, mem_union]
    constructor
    · rintro ⟨hi, hp | hq⟩
      · exact hp
      · exact ((mem_filter.mp (hQ hq)).2 (mem_filter.mp hi).2).elim
    exact fun hp ↦ ⟨hP hp, .inl hp⟩
  have hd : score (misses I u v) u w = Q.card := by
    apply congrArg Finset.card
    ext i
    rw [mem_filter, hw i, mem_union]
    constructor
    · rintro ⟨hi, hp | hq⟩
      · exact ((mem_filter.mp hi).2 (mem_filter.mp (hP hp)).2).elim
      exact hq
    exact fun hq ↦ ⟨hQ hq, .inr hq⟩
  refine ⟨w, ?_⟩
  obtain ⟨he, hf⟩ := score_split I u v w
  have := score_add_opposite (misses I u v) u w
  omega

theorem middle_pair (he : I.card = 2 * h) (hg : ¬ OddGap I u v) :
    ∃ w, score I u w = h ∧ score I v w = h := by
  have hc := match_miss I u v
  unfold OddGap at hg
  obtain ⟨w, ha, hd⟩ := scores_exist (I := I) (u := u) (v := v)
    (x := (agreements I u v).card / 2) (y := (misses I u v).card / 2) (by omega) (by omega)
  exact ⟨w, by omega, by omega⟩

theorem near_pair (he : I.card = 2 * h) (hg : OddGap I u v) :
    ∃ w, score I u w = h ∧ score I v w = h + 1 := by
  have hc := match_miss I u v
  unfold OddGap at hg
  obtain ⟨w, ha, hd⟩ := scores_exist (I := I) (u := u) (v := v)
    (x := ((agreements I u v).card + 1) / 2) (y := (misses I u v).card / 2) (by omega) (by omega)
  exact ⟨w, by omega, by omega⟩

/-- The parity obstruction in simultaneous binary choices. -/
def Conflict (R S : Rank (Side ι)) (I : Finset ι) : Prop :=
  ∃ u v, SplitAt R I u ∧ SplitAt S I v ∧ OddGap I u v

theorem Conflict.swap (hc : Conflict R S I) : Conflict S R I := by
  obtain ⟨u, v, hu, hv, hg⟩ := hc
  exact ⟨v, u, hv, hu, hg.swap⟩

theorem Conflict.not_common (hc : Conflict R S I) (hR : Valid R I) (hS : Valid S I) :
    ¬ Common R S I := by
  obtain ⟨u, v, hu, hv, hg⟩ := hc
  rintro ⟨w, hr, hs⟩
  have := (hu.feas_iff hR).mp hr
  have := (hv.feas_iff hS).mp hs
  exact hg.ne_scores w (by omega)

theorem conflict_of_split (hu : SplitAt R I u) (hR : Valid R I) (hS : Valid S I)
    (bS : Balanced S I) (hn : ¬ Common R S I) : Conflict R S I := by
  have he := hu.1.symm
  have hg : Avoids S I u (R (sel I u)) := by
    intro w hw hs
    exact hn ⟨w, (hu.feas_iff hR).mpr (by rw [hs, hu.1]), hw⟩
  obtain ⟨v, hv⟩ := missing_middle hS bS he hg
  refine ⟨u, v, hu, hv, ?_⟩
  by_contra hgap
  obtain ⟨w, hw, hd⟩ := middle_pair he hgap
  exact hn ⟨w, (hu.feas_iff hR).mpr (by rw [hw, hu.1]),
    (hv.feas_iff hS).mpr (by rw [hd, hu.1])⟩

end Rota.Binary
