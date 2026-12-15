import Arithmetic.Bases.LabelledGirth.RotaGirthEvents

/-!
# The finite high-girth theorem after planting

Three exceptional events cover every trial if a solution fails to exist.
Their unconditional probabilities add to less than one. For the large event,
the union bound over hyperplanes is taken only after conditioning on the
permutations and the outer mask. This is what permits using the visible set.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {n d a b p s₀ : ℕ} {t : ℝ} {M : Matroid α} {c : α → ι}

namespace PlantedData
variable [DecidableEq ι] (D : PlantedData n d a p M c)

abbrev Trials := Shuffles D.P × Mask ι × Mask ι

def trialLaw (ha : 0 < a) (hb : 0 < b) : Law D.Trials :=
  (shuffleLaw D.P).pair ((marks (ι × ι) ha).pair (marks (ι × ι) hb))

omit [Fintype α] in
lemma outer_prob (params : Params n d a b p s₀ t) (hι : Fintype.card ι = n) :
    (D.trialLaw params.apos params.b_pos).prob (fun w ↦ ¬ Good n a w.2.1) ≤ 1 / 4 := by
  unfold trialLaw
  simp only [Law.prob_pair, Law.prob_const, Law.avg_const]
  exact (outer_bad hι params.apos).trans params.outer.le

lemma small_prob (hcount : CountAssertion α) (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hg : HighGirth M n d) :
    (D.trialLaw params.apos params.b_pos).prob
      (fun w ↦ (D.shuffled w.1).Small s₀ w.2.1 w.2.2) ≤ 1 / 4 := by
  let μ := D.trialLaw params.apos params.b_pos
  let L (j : ι) := Candidates M (D.F j) (D.Z j) (D.F j \ D.Z j) s₀ s₀
  let E (j : ι) (H : L j) (w : D.Trials) :=
    p ≤ (D.gapSet j H).ncard ∧ Miss (D.shuffled w.1).A w.2.1 w.2.2 j (D.gapSet j H)
  let r := Real.exp (-(p : ℝ) / (n * a * b : ℝ))
  have he (j : ι) (H : L j) : μ.prob (E j H) ≤ r := by
    apply μ.prob_le_of_guard (Real.exp_pos _).le
    intro hp
    unfold μ trialLaw
    simp only [Law.prob_pair]
    exact D.miss_bound hι params.npos params.apos params.b_pos j _ (D.gap_sub j H) hp
  have hj (j : ι) : μ.prob (fun w ↦ ∃ H, E j H w) ≤ (familySize n d p s₀ : ℝ) * r :=
    μ.prob_exists_card (E j)
      (D.card_candidates hcount params hα hM hr hg j _ Set.Subset.rfl (D.size_ge params.apos j) s₀)
      (Real.exp_pos _).le (he j)
  apply (μ.prob_exists_le_mul (fun j w ↦ ∃ H, E j H w) hj).trans
  rw [hι, ← mul_assoc]
  exact params.small.le

lemma large_at_prob (hcount : CountAssertion α) (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hg : HighGirth M n d) {B : Mask ι} (hB : Good n a B)
    (j : ι) (s : ℕ) (hs : s ≤ n^2) :
    (marks (ι × ι) params.b_pos).prob (D.LargeAt s₀ B j s) ≤
      1 / 4 / ((n : ℝ) * ↑(n^2)) := by
  let μ := marks (ι × ι) params.b_pos
  let L := Candidates M (D.F j) (D.Z j) (D.visible B j) s₀ s
  let E (H : L) (C : Mask ι) :=
    let Y := D.gapSet j H
    Y.ncard = s ∧ a * (Y ∩ movable D.A (frozen D.P B C) j).ncard + Y.ncard ≤ a * Y.ncard
  let r := Real.exp ((2 * Real.exp t / (b : ℝ) - t / a) * s / n)
  have he (H : L) : μ.prob (E H) ≤ r := by
    apply μ.prob_le_of_guard (Real.exp_pos _).le
    intro hh
    have hu := D.hidden_bound hι params.npos params.apos params.b_pos t params.t_pos.le j _
      (D.gap_sub j H) B
    exact hu.trans_eq (by rw [hh])
  unfold LargeAt
  apply μ.prob_le_of_guard (by positivity)
  intro hlarge
  have hcard : Fintype.card L ≤ familySize n d p s :=
    D.card_candidates hcount params hα hM hr hg j _ Set.inter_subset_left
      (D.visible_ge hι params.apos hB j) s
  refine (μ.prob_exists_card E hcard (Real.exp_pos _).le he).trans ?_
  have hn := params.npos
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n:ℝ) * ↑(n^2)), mul_comm,
    ← mul_assoc]
  exact (params.large s hlarge hs).le

lemma large_prob (hcount : CountAssertion α) (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hg : HighGirth M n d) :
    (D.trialLaw params.apos params.b_pos).prob
      (fun w ↦ Good n a w.2.1 ∧ (D.shuffled w.1).Large s₀ w.2.1 w.2.2) ≤ 1 / 4 := by
  unfold trialLaw
  simp only [Law.prob_pair]
  apply Law.avg_le_const
  intro σ
  apply Law.avg_le_const
  intro B
  let μ := marks (ι × ι) params.b_pos
  apply μ.prob_le_of_guard (by norm_num)
  intro hB
  let E (j : ι) (k : Fin (n^2)) := (D.shuffled σ).LargeAt s₀ B j (k.val + 1)
  have he (j : ι) (k : Fin (n^2)) :
      μ.prob (E j k) ≤ 1 / 4 / ((n : ℝ) * ↑(n^2)) :=
    (D.shuffled σ).large_at_prob hcount params hι hα hM hr hg hB j _ k.isLt
  apply (μ.prob_exists_le_mul (fun j C ↦ ∃ k, E j k C) fun j ↦
    μ.prob_exists_le_mul (E j) (he j)).trans
  have hn := params.npos
  rw [hι, Fintype.card_fin, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

end PlantedData

theorem solve_of_plant (hlocal : LocalAssertion α ι) (hcount : CountAssertion α)
    (params : Params n d a b p s₀ t) (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) (D : PlantedData n d a p M c) : Solved M c := by
  by_contra hno
  let μ := D.trialLaw params.apos params.b_pos
  let O (w : D.Trials) := ¬ Good n a w.2.1
  let S (w : D.Trials) := (D.shuffled w.1).Small s₀ w.2.1 w.2.2
  let L (w : D.Trials) := Good n a w.2.1 ∧ (D.shuffled w.1).Large s₀ w.2.1 w.2.2
  have he : 1 ≤ μ.prob (fun w ↦ O w ∨ S w ∨ L w) := by
    apply μ.const_le_avg
    intro w
    exact (bit_of_true ((D.shuffled w.1).exceptional
      hlocal params hι hα hM hr hg hc hno w.2.1 w.2.2)).symm.le
  have hu : 1 ≤ μ.prob O + (μ.prob S + μ.prob L) :=
    (he.trans (μ.prob_or_le O (fun w ↦ S w ∨ L w))).trans
      (add_le_add le_rfl (μ.prob_or_le S L))
  have ho : μ.prob O ≤ 1/4 := D.outer_prob params hι
  have hs : μ.prob S ≤ 1/4 := D.small_prob hcount params hι hα hM hr hg
  have hl : μ.prob L ≤ 1/4 := D.large_prob hcount params hι hα hM hr hg
  linarith only [hu,ho,hs,hl]

end Rota.Girth
