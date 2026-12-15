import Arithmetic.Bases.Exchanges.RotaTreeJoin

/-!
# Joint draws for disjoint request trees

The donor cell is sampled before testing whether the two child footprints
and the designated source and donor columns are compatible. Two uniform
bounds will be maintained on each column of the forest. The first controls
arbitrary prices and the second controls the price of one fixed column.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {ι β : Type*} [Fintype ι] [Fintype β] {n : ℕ} {Flag : ι → Option ι → Prop}
    {L : ι → Option ι → Set (ι × ι)} {D : Forest ι}

structure Lists (n : ℕ) (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) : Prop where
  card : ∀ j k, Flag j k → (L j k).ncard = 27*n
  other : ∀ j k, Flag j k → ∀ i l, (i,l) ∈ L j k → l ≠ j
  disjoint : ∀ j k k', Flag j k → Flag j k' → k ≠ k' → Disjoint (L j k) (L j k')

structure Light (D : Forest ι) : Prop where
  bound : ∀ j w, (∀ q, 0 ≤ w q) →
    19 * (∑ k, Tree.cost (D j k) w ^ 2) ≤ 4 * ∑ q, w q ^ 2
  mark : ∀ j q, 90 * (∑ k, hit (D j k) q ^ 2) ≤ 1

lemma Light.one (h : Light D) (j : ι) (k : Option ι) (w : ι → ℝ)
    (hw : ∀ q, 0 ≤ w q) : 19 * cost (D j k) w ^ 2 ≤ 4 * ∑ q, w q ^ 2 :=
  (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k ↦ Tree.cost (D j k) w ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k))
    (by norm_num : (0:ℝ) ≤ 19)).trans (h.bound j w hw)

lemma Light.hit_sq (h : Light D) (j : ι) (k : Option ι) :
    ∑ q, hit (D j k) q ^ 2 ≤ 4 / 19 := by
  have he := h.one j k _ (hit_nonneg (D j k))
  rw [cost_eq] at he
  simp only [← sq] at he
  nlinarith only [he]

lemma Light.overlap (h : Light D) (j l : ι) (k : Option ι) :
    (independent (D j k) (D l k)).prob (fun z ↦ ∃ q, q ∈ z.1 ∧ q ∈ z.2) ≤ 4 / 19 := by
  let μ := independent (D j k) (D l k)
  refine (μ.prob_exists_le (fun q z ↦ q ∈ z.1 ∧ q ∈ z.2)).trans ?_
  have he (q : ι) : μ.prob (fun z ↦ q ∈ z.1 ∧ q ∈ z.2) ≤
      (hit (D j k) q ^ 2 + hit (D l k) q ^ 2) * (1/2) := by
    rw [show μ.prob (fun z ↦ q ∈ z.1 ∧ q ∈ z.2) = hit (D j k) q * hit (D l k) q from
      independent_and _ _ (fun A ↦ q ∈ A) (fun A ↦ q ∈ A)]
    nlinarith only [sq_nonneg (hit (D j k) q - hit (D l k) q)]
  refine (sum_le_sum (s := univ) fun q _ ↦ he q).trans ?_
  rw [← sum_mul, sum_add_distrib]
  linarith only [h.hit_sq j k, h.hit_sq l k]

lemma Light.clash (h : Light D) (j l : ι) (k : Option ι) :
    (independent (D j k) (D l k)).prob (fun z ↦ ¬ Compatible j l z) ≤
      hit (D j k) l + (hit (D l k) j + 4/19) := by
  let μ := independent (D j k) (D l k)
  let P (z : Set ι × Set ι) := l ∈ z.1
  let Q (z : Set ι × Set ι) := j ∈ z.2
  let R (z : Set ι × Set ι) := ∃ q, q ∈ z.1 ∧ q ∈ z.2
  have hp : μ.prob P = hit (D j k) l := independent_left _ _ (fun A ↦ l ∈ A)
  have hq : μ.prob Q = hit (D l k) j := independent_right _ _ (fun A ↦ j ∈ A)
  have hr : μ.prob R ≤ 4/19 := h.overlap j l k
  refine le_trans ?_ (add_le_add hp.le (add_le_add hq.le hr))
  refine le_trans ?_ (add_le_add le_rfl (μ.prob_or_le Q R))
  refine le_trans ?_ (μ.prob_or_le P (fun z ↦ Q z ∨ R z))
  apply μ.prob_mono
  intro z hz
  by_contra hn
  exact hz ⟨fun h ↦ hn (Or.inl h), fun h ↦ hn (Or.inr (Or.inl h)),
    Set.disjoint_left.mpr fun q ha hb ↦ hn (Or.inr (Or.inr ⟨q,ha,hb⟩))⟩

lemma retain (μ : Law β) {P : β → Prop} (hp : 3/4 ≤ μ.prob P)
    (g f : β → ℝ) (hn : ∀ x, 0 ≤ f x) (hg : ∀ x, P x → g x ≤ f x) :
    3 * (selectLaw μ P (by linarith only [hp])).avg g ≤ 4 * μ.avg f := by
  have hp' : 0 < μ.prob P := by linarith
  simp only [Law.avg, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  change 3 * (μ.mass x * bit (P x) / μ.prob P * g x) ≤ 4 * (μ.mass x * f x)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hp']
  have hnm := mul_nonneg (μ.nonneg x) (hn x)
  by_cases hx : P x
  · rw [bit_of_true hx, mul_one]
    linarith only [mul_le_mul_of_nonneg_left (hg x hx) (μ.nonneg x),
      mul_le_mul_of_nonneg_left hp hnm]
  · rw [bit_of_false hx, mul_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hnm) hp'.le

end Rota.Girth.River
