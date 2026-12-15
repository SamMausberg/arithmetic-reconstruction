import Arithmetic.Bases.Exchanges.RotaTreeCells

/-!
# The update preserves the cost bound and contracts total error

Disjointness is needed only within a source column. Summing over the two
children of a cell contributes one local row sum and one sum over all columns.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Tree
open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ} {Flag : ι → Option ι → Prop}
    {L : ι → Option ι → Set (ι × ι)} {D : Forest ι}

private lemma cell_sums (hι : Fintype.card ι = n) (f : ι → Option ι → ℝ)
    (hf : ∀ j k, 0 ≤ f j k) (j : ι) :
    (∑ z : ι × ι, (f j (some z.1) + f z.2 (some z.1))) ≤
      (n : ℝ) * (∑ k, f j k) + ∑ l, ∑ k, f l k := by
  have he (l : ι) : (∑ i, f l (some i)) ≤ ∑ k, f l k := by
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (hf l none)
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply add_le_add
  · simp only [sum_const, card_univ, hι, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (he j) (by positivity)
  · rw [sum_comm]
    exact sum_le_sum fun i _ ↦ he i

lemma update_small (F : Fan n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Small D) : Small (update F hn h) := by
  intro j w hw
  let f (j : ι) (k : Option ι) := cost (D j k) w ^ 2
  let W := ∑ q, w q ^ 2
  have hW : 0 ≤ W := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf (l : ι) : 64 * (∑ k, f l k) ≤ W := h l w hw
  have hs : 64 * (∑ l, ∑ k, f l k) ≤ (n:ℝ) * W := by
    rw [mul_sum]
    simpa only [sum_const, card_univ, hι, nsmul_eq_mul] using
      sum_le_sum (s := univ) fun l _ ↦ hf l
  have hx := cell_sums hι f (fun _ _ ↦ sq_nonneg _) j
  have he : (∑ z : ι × ι, w z.2 ^ 2) = (n:ℝ)*W := by
    simp [Fintype.sum_prod_type, W, hι]
  have hu := cost_update F hn h j hw
  simp only [← mul_sum, add_assoc, sum_add_distrib] at hu
  rw [he] at hu
  rw [sum_add_distrib] at hx
  change 1000 * (n:ℝ) * (∑ k, cost (update F hn h j k) w ^ 2) ≤
    12 * ((n:ℝ)*W + ((∑ z : ι × ι, f j (some z.1)) + ∑ z : ι × ι, f z.2 (some z.1))) at hu
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  change (n:ℝ) * _ ≤ (n:ℝ) * W
  linarith only [hu, hx, hs, mul_le_mul_of_nonneg_left (hf j) (show (0:ℝ) ≤ n by positivity),
    mul_nonneg (show (0:ℝ) ≤ n by positivity) hW]

def totalError (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (D : Forest ι) : ℝ := ∑ j, ∑ k, error Flag L j k (D j k)

lemma total_nonneg (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (D : Forest ι) : 0 ≤ totalError Flag L D :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ error_nonneg ..

lemma error_le_total (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (D : Forest ι) (j : ι) (k : Option ι) :
    error Flag L j k (D j k) ≤ totalError Flag L D := by
  let f (j : ι) (k : Option ι) := error Flag L j k (D j k)
  have hn (j : ι) (k : Option ι) : 0 ≤ f j k := error_nonneg ..
  exact (single_le_sum (f := f j) (fun i _ ↦ hn _ i) (mem_univ k)).trans
    (single_le_sum (f := fun i ↦ ∑ k, f i k)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ hn _ _) (mem_univ j))

lemma update_error (F : Fan n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Small D) : 250 * totalError Flag L (update F hn h) ≤ totalError Flag L D := by
  let f (j : ι) (k : Option ι) := error Flag L j k (D j k)
  have he (j : ι) :
      1000 * (n:ℝ) * (∑ k, error Flag L j k (update F hn h j k)) ≤
        2 * ((n:ℝ) * (∑ k, f j k) + totalError Flag L D) := by
    apply (error_update F hn h j).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cell_sums hι f (fun _ _ ↦ error_nonneg ..) j)
      (by norm_num)
  have hu := sum_le_sum (s := univ) fun j _ ↦ he j
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, hι, nsmul_eq_mul] at hu
  change 1000 * (n:ℝ) * totalError Flag L (update F hn h) ≤
    2 * ((n:ℝ) * totalError Flag L D + (n:ℝ) * totalError Flag L D) at hu
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hu]

end Rota.Girth.Tree
