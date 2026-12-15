import Arithmetic.Bases.Exchanges.RotaTreeLaw

/-!
# A quadratic budget controls rejection

For each source column, bound the squared expected costs simultaneously over
its requests, for every nonnegative cost function on columns. Using a
single footprint's inclusion probabilities as the cost function controls
the chance of collisions between two independent footprints.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Tree
open Finset

variable {ι : Type*} [Fintype ι]

abbrev Forest (ι : Type*) [Fintype ι] := ι → Option ι → Law (Set ι)

def expense (w : ι → ℝ) (A : Set ι) : ℝ := ∑ q, bit (q ∈ A) * w q

def cost (μ : Law (Set ι)) (w : ι → ℝ) : ℝ := μ.avg (expense w)

def hit (μ : Law (Set ι)) (q : ι) := μ.prob (fun A ↦ q ∈ A)

def Small (D : Forest ι) : Prop :=
  ∀ j w, (∀ q, 0 ≤ w q) → 64 * (∑ k, cost (D j k) w ^ 2) ≤ ∑ q, w q ^ 2

lemma hit_nonneg (μ : Law (Set ι)) (q : ι) : 0 ≤ hit μ q :=
  μ.const_le_avg (fun _ ↦ bit_nonneg _)

lemma expense_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Set ι) : 0 ≤ expense w A :=
  sum_nonneg fun q _ ↦ mul_nonneg (bit_nonneg _) (hw q)

lemma cost_nonneg (μ : Law (Set ι)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ cost μ w :=
  μ.const_le_avg (expense_nonneg hw)

lemma cost_eq (μ : Law (Set ι)) (w : ι → ℝ) :
    cost μ w = ∑ q, hit μ q * w q := by
  unfold cost expense
  rw [μ.avg_sum univ (fun q A ↦ bit (q ∈ A) * w q)]
  exact sum_congr rfl fun q _ ↦ μ.avg_mul_const _ _

lemma expense_one (A : Set ι) : expense (fun _ ↦ 1) A = A.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp [expense, bit]

lemma expense_insert (l : ι) (A B : Set ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    expense w (insert l (A ∪ B)) ≤ w l + expense w A + expense w B := by
  have hw' : w l = ∑ q, bit (q = l) * w q := by
    rw [sum_eq_single l]
    · simp
    · exact fun q _ h ↦ by simp [h]
    · simp
  unfold expense
  conv_rhs => lhs; lhs; rw [hw']
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hw q)
  change bit (q = l ∨ q ∈ A ∨ q ∈ B) ≤ _
  rw [add_assoc]
  exact (bit_or_le _ _).trans (add_le_add le_rfl (bit_or_le _ _))

variable {D : Forest ι}

lemma Small.single (h : Small D) (j : ι) (k : Option ι) (w : ι → ℝ)
    (hw : ∀ q, 0 ≤ w q) : 64 * cost (D j k) w ^ 2 ≤ ∑ q, w q ^ 2 :=
  (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k ↦ cost (D j k) w ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k))
    (by norm_num : (0:ℝ) ≤ 64)).trans (h j w hw)

lemma Small.hit_sq (h : Small D) (j : ι) (k : Option ι) :
    ∑ q, hit (D j k) q ^ 2 ≤ 1 / 64 := by
  have he := h.single j k _ (hit_nonneg (D j k))
  rw [cost_eq] at he
  simp only [← sq] at he
  nlinarith only [he]

lemma Small.hit_le (h : Small D) (j : ι) (k : Option ι) (q : ι) :
    hit (D j k) q ≤ 1 / 8 := by
  have hq := (single_le_sum (f := fun u ↦ hit (D j k) u ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ q)).trans (h.hit_sq j k)
  nlinarith only [hq]

/-- The own caller exclusions follow from valid child footprints. -/
def Compatible (j l : ι) (z : Set ι × Set ι) : Prop :=
  l ∉ z.1 ∧ j ∉ z.2 ∧ Disjoint z.1 z.2

lemma Small.overlap (h : Small D) (j l : ι) (k : Option ι) :
    (independent (D j k) (D l k)).prob (fun z ↦ ∃ q, q ∈ z.1 ∧ q ∈ z.2) ≤ 1/64 := by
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

lemma Small.accept (h : Small D) (j l : ι) (k : Option ι) :
    1/2 ≤ (independent (D j k) (D l k)).prob (Compatible j l) := by
  let μ := independent (D j k) (D l k)
  let P (z : Set ι × Set ι) := l ∈ z.1
  let Q (z : Set ι × Set ι) := j ∈ z.2
  let R (z : Set ι × Set ι) := ∃ q, q ∈ z.1 ∧ q ∈ z.2
  have hp : μ.prob P ≤ 1/8 :=
    (independent_left _ _ (fun A ↦ l ∈ A)).le.trans (h.hit_le j k l)
  have hq : μ.prob Q ≤ 1/8 :=
    (independent_right _ _ (fun A ↦ j ∈ A)).le.trans (h.hit_le l k j)
  have hr : μ.prob R ≤ 1/64 := h.overlap j l k
  have hu : μ.prob (fun z ↦ ¬ Compatible j l z) ≤ μ.prob P + (μ.prob Q + μ.prob R) := by
    refine le_trans ?_ (add_le_add le_rfl (μ.prob_or_le Q R))
    refine le_trans ?_ (μ.prob_or_le P (fun z ↦ Q z ∨ R z))
    apply μ.prob_mono
    intro z hz
    by_contra hn
    exact hz ⟨fun h ↦ hn (Or.inl h), fun h ↦ hn (Or.inr (Or.inl h)),
      Set.disjoint_left.mpr fun q ha hb ↦ hn (Or.inr (Or.inr ⟨q,ha,hb⟩))⟩
  rw [prob_compl] at hu
  change 1/2 ≤ μ.prob (Compatible j l)
  linarith only [hu, hp, hq, hr]

end Rota.Girth.Tree
