import Arithmetic.Bases.Exceptional.RotaTwoRowsFlip

/-!
# An aggregate rank inequality excludes the final obstruction

If no slot allows the reversal, the two split parts at that slot are parallel
whenever their effective labels disagree. Summing this rank bound over all
slots gives a strict contradiction by odd parity and submodularity.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] {P R : Rank α} {Q : ι → Rank α}
variable {B C E X Y : Finset α} {c d : ι → α → Bool} {u v : Word ι}

theorem Projection.union_le_one (hp : Projection P E)
    (hx : X ⊆ E) (hy : Y ⊆ E) (hne : X.Nonempty) (hne' : Y.Nonempty)
    (hpar : ∀ x ∈ X, ∀ y ∈ Y, Par P x y) : P (X ∪ Y) ≤ 1 := by
  obtain ⟨x, hxX⟩ := hne
  obtain ⟨y, hyY⟩ := hne'
  have hxy : P.Spans {x} Y := .of_forall (fun z hz ↦ (hpar _ hxX _ hz).spans hp (hx hxX))
  have hyx : P.Spans {y} X := .of_forall (fun z hz ↦ (hpar _ hz _ hyY).symm.spans hp (hy hyY))
  have hs := (hxy.subset (singleton_subset_iff.mpr hyY)).trans hyx
  exact (hs.union hxy).le.trans (hp.single _ (hx hxX)).le

variable [DecidableEq ι] [Fintype ι] [Nonempty ι]

theorem mixed_rank_sum (hB : B.card = Fintype.card ι) (hC : C.card = Fintype.card ι)
    (hp : ∀ i, Projection (Q i) (B ∪ C))
    (hu : SplitAt (sys B c) univ u) (hv : SplitAt (sys C d) univ v)
    (hpar : ∀ i, ∀ x ∈ B, ∀ y ∈ C, c i x ≠ d i y → Par (Q i) x y) :
    ∑ i, Q i (part B c u ∪ part C d v) ≤ Fintype.card ι + score univ u v := by
  have hle : ∀ i, Q i (part B c u ∪ part C d v) ≤ 1 + (if v i = u i then 1 else 0) := by
    intro i
    by_cases he : v i = u i
    · rw [if_pos he]
      exact (hp i).upper _
    rw [if_neg he, Nat.add_zero]
    refine (hp i).union_le_one ((part_subset _ _ _).trans subset_union_left)
      ((part_subset _ _ _).trans subset_union_right) (part_nonempty hu) (part_nonempty hv) ?_
    intro x hx y hy
    obtain ⟨hx', hxi⟩ := (mem_part hB hu i).mp hx
    obtain ⟨hy', hyi⟩ := (mem_part hC hv i).mp hy
    exact hpar i x hx' y hy' (by rw [hxi, hyi]; exact Ne.symm he)
  have hh := sum_le_sum (s := univ) (fun i _ ↦ hle i)
  simpa [sum_add_distrib, score, card_filter] using hh

theorem reversal_exists (hB : B.card = Fintype.card ι) (hC : C.card = Fintype.card ι)
    (hb : R.Indep B) (hc : R.Indep C) (hp : ∀ i, Projection (Q i) (B ∪ C))
    (ha : Aggregate R Q (B ∪ C))
    (hu : SplitAt (sys B c) univ u) (hv : SplitAt (sys C d) univ v) (hg : OddGap univ u v) :
    ∃ i, ∃ x ∈ B, ∃ y ∈ C, c i x ≠ d i y ∧ 2 ≤ Q i {x,y} := by
  by_contra! hn
  have hpar : ∀ i, ∀ x ∈ B, ∀ y ∈ C, c i x ≠ d i y → Par (Q i) x y :=
    fun i x hx y hy h ↦ Nat.le_of_lt_succ (hn i x hx y hy h)
  let X := part B c u
  let Y := part C d v
  let Z := part C d (opposite v)
  have h₁ : 2 * R (X ∪ Y) ≤ Fintype.card ι + score univ u v :=
    (ha _ (union_subset_union (part_subset _ _ _) (part_subset _ _ _))).trans
      (mixed_rank_sum hB hC hp hu hv hpar)
  have h₂ : 2 * R (X ∪ Z) ≤ Fintype.card ι + score univ u (opposite v) :=
    (ha _ (union_subset_union (part_subset _ _ _) (part_subset _ _ _))).trans
      (mixed_rank_sum hB hC hp hu hv.swap hpar)
  have hX : 2 * R X ≥ Fintype.card ι :=
    (part_card hu).ge.trans (Nat.mul_le_mul_left 2 (hb _ (part_subset _ _ _)))
  have hY : Fintype.card ι ≤ R C := hC.ge.trans hc.le
  have hsub := R.sub (X ∪ Y) (X ∪ Z)
  have hl := R.mono (show X ⊆ (X ∪ Y) ∩ (X ∪ Z) from subset_inter subset_union_left subset_union_left)
  have hr : R C ≤ R (X ∪ Y ∪ (X ∪ Z)) := by
    apply R.mono
    rw [← part_union hC hv]
    exact union_subset_union subset_union_right subset_union_right
  have he := part_card hu
  have hs := score_opposite_add univ u v
  have hm : score univ u v + (misses univ u v).card = Fintype.card ι :=
    (match_miss _ _ _).trans card_univ
  rw [card_univ] at hs
  unfold OddGap at hg
  omega

/-- Two-row completion in arbitrary slot projections with aggregate rank. -/
theorem complete [Nonempty α]
    (hB : B.card = Fintype.card ι) (hC : C.card = Fintype.card ι)
    (hb : R.Indep B) (hc : R.Indep C) (hp : ∀ i, Projection (Q i) (B ∪ C))
    (ha : Aggregate R Q (B ∪ C)) : Completes Q B C := by
  obtain ⟨f, a, b, hm⟩ := ha.marks hp subset_union_left hb hB
  obtain ⟨g, d, e, hn⟩ := ha.marks hp subset_union_right hc hC
  obtain ⟨c, hs, hleft, hright⟩ := hm.color hn hp
  rcases common_or_conflict (valid hB c) (valid hC (reverse c))
    (hm.balanced hleft) (hn.balanced hright) with hw | ho
  · exact completes_of_common hs hw
  obtain ⟨u, v, hu, hv, hg⟩ := ho
  obtain ⟨i, x, hx, y, hy, hxy, hq⟩ := reversal_exists hB hC hb hc hp ha hu hv hg
  exact completes_of_reversal hB hC hs hu hv hg hx hy hxy hq

end Rota.TwoRows
