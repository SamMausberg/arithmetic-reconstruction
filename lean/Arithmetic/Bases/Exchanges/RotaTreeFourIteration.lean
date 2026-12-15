import Arithmetic.Bases.Exchanges.RotaTreeFourBudget

/-!
# Disjoint lists and the two iteration estimates

If f has sum at most b at each source, the updated budget has source sum
at most 32(9W + 22b) / 10^6 where W is the total direct weight. Taking
b = W/1600 proves invariance of Small. Taking W = 0 contracts errors.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree
variable {ι : Type*} [Fintype ι] {D : Forest ι} {n : ℕ}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}
    {w : ι → ℝ} {f : ι → Option ι → ℝ}

lemma lists_sum (F : Fan n Flag L R) (hn : 0 < n) (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k, 0 ≤ f j k)
    (j : ι) : 1000000 * (n:ℝ) * (∑ k, budget n Flag L w f j k) ≤ ∑ z, cell n w f j z := by
  let H (k : Option ι) (z : ι × ι) := Flag j k ∧ z ∈ L j k
  let a (k : Option ι) (z : ι × ι) := if H k z then cell n w f j z else 0
  have hs (k : Option ι) : 1000000 * (n:ℝ) * budget n Flag L w f j k = ∑ z, a k z := by
    by_cases hk : Flag j k
    · simp only [budget, a, H, hk, true_and]
      exact mul_div_cancel₀ _ (by positivity)
    · simp [a,H,hk,budget]
  rw [mul_sum]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  by_cases hz : ∃ k, H k z
  · obtain ⟨k,hk⟩ := hz
    rw [sum_eq_single k]
    · simp [a,hk]
    · intro l _ hlk
      have hl : ¬ H l z := fun h ↦
        Set.disjoint_left.mp (F.disjoint j l k h.1 hk.1 hlk) h.2 hk.2
      simp [a,hl]
    · simp
  · have hno := not_exists.mp hz
    simpa [a,hno] using cell_nonneg hw hf n j z

lemma cell_sum (hι : Fintype.card ι = n) (hn : 0 < n) (j : ι) :
    (∑ z, cell n w f j z) = 32 * (9 * (n:ℝ) * (∑ q, w q) +
      (n:ℝ) * (∑ i, f j (some i)) + 21 * (∑ i, rowSum f i)) := by
  rw [Fintype.sum_prod_type]
  simp only [cell, ← mul_sum, sum_add_distrib, sum_const, card_univ, hι, nsmul_eq_mul]
  unfold rowSum
  field_simp
  ring

lemma budget_sum (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n)
    (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k, 0 ≤ f j k) {b : ℝ} (hb : ∀ j, (∑ k, f j k) ≤ b)
    (j : ι) :
    1000000 * (∑ k, budget n Flag L w f j k) ≤ 32 * (9 * (∑ q, w q) + 22 * b) := by
  have hu := (lists_sum F hn hw hf j).trans_eq (cell_sum hι hn j)
  have he (l : ι) : (∑ i, f l (some i)) ≤ b := by
    refine le_trans ?_ (hb l)
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (hf l none)
  have hs : (∑ i, rowSum f i) ≤ (n:ℝ)*b := by
    unfold rowSum
    rw [sum_comm]
    simpa only [sum_const,card_univ,hι,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun l _ ↦ he l
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hu,hs,mul_le_mul_of_nonneg_left (he j) (by positivity : (0:ℝ) ≤ n)]

lemma update_small (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Small D) : Small (update Flag L R h) := by
  intro w hw
  obtain ⟨f,hf,hu⟩ := h w hw
  refine ⟨_,cost_budget F hι hn h hw hf,?_⟩
  intro j
  have hf' (l : ι) (k : Option ι) : 0 ≤ f l k := (sq_nonneg _).trans (hf l k j j)
  have hb (l : ι) : (∑ k, f l k) ≤ (∑ q, w q ^ 2) / 1600 := by linarith only [hu l]
  have hs := budget_sum F hι hn (fun i ↦ sq_nonneg (w i)) hf' hb j
  have hw' : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [hs,hw']

def Bounded (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)) (R : Routes ι)
    (D : Forest ι) (b : ℝ) : Prop :=
  ∃ f : ι → Option ι → ℝ,
    (∀ j k r t, error Flag L R j k r t (D j k r t) ≤ f j k) ∧ (∀ j, (∑ k, f j k) ≤ b)

lemma Bounded.single {b : ℝ} (h : Bounded Flag L R D b) (j : ι) (k : Option ι) (r t : ι) :
    error Flag L R j k r t (D j k r t) ≤ b := by
  obtain ⟨f,hf,hb⟩ := h
  have hn (k : Option ι) : 0 ≤ f j k := (error_nonneg ..).trans (hf j k r t)
  exact (hf j k r t).trans
    ((single_le_sum (f := f j) (fun i _ ↦ hn i) (mem_univ k)).trans (hb j))

lemma update_error (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Small D) {b : ℝ} (hb : 0 ≤ b) (he : Bounded Flag L R D b) :
    Bounded Flag L R (update Flag L R h) (b/2) := by
  obtain ⟨f,hf,hu⟩ := he
  refine ⟨_,error_budget F hι hn h hf,?_⟩
  intro j
  have hf' (l : ι) (k : Option ι) : 0 ≤ f l k := (error_nonneg ..).trans (hf l k j j)
  have hs := budget_sum F hι hn (w := fun _ ↦ 0) (fun _ ↦ le_rfl) hf' hu j
  rw [sum_const_zero] at hs
  linarith only [hs,hb]

end Rota.Girth.Four
