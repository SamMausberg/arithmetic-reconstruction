import Arithmetic.Bases.Exchanges.RotaTreeFourDraw

/-!
# Cost and error majorants after one iteration

For fixed (i,l), the third-column draw costs at most 4/n times the sum
over all columns. The fourth-column child costs at most (4/n)^2 times
the total over all columns and rows because the auxiliary rows are distinct.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree
variable {ι : Type*} [Fintype ι] {D : Forest ι} {n : ℕ}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}
    {w : ι → ℝ} {f : ι → Option ι → ℝ}

def rowSum (f : ι → Option ι → ℝ) (i : ι) := ∑ m, f m (some i)
def cell (n : ℕ) (w : ι → ℝ) (f : ι → Option ι → ℝ) (j : ι) (z : ι × ι) :=
  32 * (w z.2 + (4/(n:ℝ)) * (∑ q, w q) + (4/(n:ℝ)) * (∑ q, w q) +
    f j (some z.1) + f z.2 (some z.1) +
    (4/(n:ℝ)) * rowSum f z.1 + (4/(n:ℝ)) * ((4/(n:ℝ)) * ∑ i, rowSum f i))

def budget (n : ℕ) (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (w : ι → ℝ) (f : ι → Option ι → ℝ) (j : ι) (k : Option ι) :=
  if Flag j k then (∑ z, if z ∈ L j k then cell n w f j z else 0) / (1000000*(n:ℝ))
  else 0

lemma rowSum_nonneg (hf : ∀ j k, 0 ≤ f j k) (i : ι) : 0 ≤ rowSum f i :=
  sum_nonneg fun _ _ ↦ hf ..

lemma cell_nonneg (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k, 0 ≤ f j k)
    (n : ℕ) (j : ι) (z : ι × ι) : 0 ≤ cell n w f j z := by
  have hW : 0 ≤ ∑ i, w i := sum_nonneg fun _ _ ↦ hw _
  have hF : 0 ≤ ∑ i, rowSum f i := sum_nonneg fun _ _ ↦ rowSum_nonneg hf _
  have hx := rowSum_nonneg hf z.1
  have hy := hw z.2
  have hz := hf j (some z.1)
  have ht := hf z.2 (some z.1)
  unfold cell
  positivity

lemma inner_bound (F : Fan n Flag L R) (hn : 0 < n)
    (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k, 0 ≤ f j k)
    {j i l : ι} {k : Option ι} (hk : Flag j k) (hz : (i,l) ∈ L j k)
    (g : ι → ι → ℝ) (hg : ∀ m ∈ R.more j i l, ∀ p ∈ R.last j i l m,
      g m p ≤ 32 * (w l + w m + w p + f j (some i) + f l (some i) +
        f m (some i) + f p (some (R.aux j i l m)))) :
    (pick j (R.more j i l)).avg (fun m ↦
      (pick j (R.last j i l m)).avg (fun p ↦ g m p)) ≤ cell n w f j (i,l) := by
  let a := (4/(n:ℝ))
  let W := ∑ q, w q
  let v (m : ι) := 32 * (w l + w m + a * W + f j (some i) + f l (some i) +
    f m (some i) + a * rowSum f (R.aux j i l m))
  have hm := F.many j k hk i l hz
  have hi (m : ι) (hm : m ∈ R.more j i l) :
      (pick j (R.last j i l m)).avg (fun p ↦ g m p) ≤ v m := by
    have hp := F.many' j k hk i l hz m hm
    apply (pick_mono _ _ (by omega) (hg m hm)).trans
    have hu := pick_limit j _ hn hp w hw
    have hv := pick_limit j _ hn hp (fun p ↦ f p (some (R.aux j i l m))) (fun _ ↦ hf ..)
    simp only [mul_comm (32:ℝ), Law.avg_mul_const,Law.avg_add,Law.avg_const]
    unfold v a W rowSum
    linarith only [hu,hv]
  apply (pick_mono _ _ (by omega) hi).trans
  have hu := pick_limit j _ hn hm w hw
  have hv := pick_limit j _ hn hm (fun m ↦ f m (some i)) (fun _ ↦ hf ..)
  have ht := pick_inj_limit j _ hn hm (rowSum f) (rowSum_nonneg hf)
    (R.aux j i l) (F.inj j k hk i l hz)
  simp only [v, mul_comm (32:ℝ), mul_comm a, Law.avg_mul_const,Law.avg_add,Law.avg_const]
  unfold a W cell
  have ha : 0 ≤ (4/(n:ℝ)) := by positivity
  have hb := mul_le_mul_of_nonneg_right ht ha
  change (pick j (R.more j i l)).avg (fun m ↦ f m (some i)) ≤
    4/(n:ℝ) * rowSum f i at hv
  linarith only [hu,hv,hb]

lemma budget_bound (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n)
    (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k, 0 ≤ f j k)
    {j : ι} {k : Option ι} (hk : Flag j k) (r t : ι)
    (g : ι → ι → ι → ι → ℝ)
    (hg : ∀ i l, (i,l) ∈ L j k → i ≠ r → i ≠ t →
      ∀ m ∈ R.more j i l, ∀ p ∈ R.last j i l m,
      g i l m p ≤ 32 * (w l + w m + w p + f j (some i) + f l (some i) +
        f m (some i) + f p (some (R.aux j i l m)))) :
    sample L R j k r t g ≤ budget n Flag L w f j k := by
  rw [budget,if_pos hk,le_div_iff₀ (by positivity : (0:ℝ) < 1000000*n), mul_comm]
  exact sample_bound F hι hn hk r t g _ (cell_nonneg hw hf n j) fun i l hz hr ht ↦
    inner_bound F hn hw hf hk hz _ (hg i l hz hr ht)

lemma cost_budget (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n) (h : Small D)
    (hw : ∀ q, 0 ≤ w q) (hf : ∀ j k r t, cost (D j k r t) w ^ 2 ≤ f j k)
    (j : ι) (k : Option ι) (r t : ι) :
    cost (update Flag L R h j k r t) w ^ 2 ≤ budget n Flag L (fun q ↦ w q ^ 2) f j k := by
  by_cases hk : Flag j k
  · let g (i l m p : ι) := cost (joined h j r t i l m p (R.aux j i l m)) w ^ 2
    have he : cost (update Flag L R h j k r t) w ^ 2 ≤ sample L R j k r t g := by
      simp only [cost, update, if_pos hk, bind_avg, sample, g]
      apply (avg_sq_le _ _).trans
      apply Law.avg_mono
      intro z
      apply (avg_sq_le _ _).trans
      apply Law.avg_mono
      intro m
      exact avg_sq_le _ _
    refine he.trans (budget_bound F hι hn (fun _ ↦ sq_nonneg _)
      (fun j k ↦ (sq_nonneg _).trans (hf j k r t)) hk r t g ?_)
    intro i l _ _ _ m _ p _
    apply (joined_square h j r t i l m p _ hw).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 32)
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (hf ..)) (hf ..)) (hf ..))
      (hf ..)
  · simp [cost, update, hk, budget, expense]

lemma error_budget (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n) (h : Small D)
    (hf : ∀ j k r t, error Flag L R j k r t (D j k r t) ≤ f j k)
    (j : ι) (k : Option ι) (r t : ι) :
    error Flag L R j k r t (update Flag L R h j k r t) ≤
      budget n Flag L (fun _ ↦ 0) f j k := by
  by_cases hk : Flag j k
  · let g (i l m p : ι) :=
      error Flag L R j k r t (joined h j r t i l m p (R.aux j i l m))
    have he : error Flag L R j k r t (update Flag L R h j k r t) = sample L R j k r t g := by
      simp only [error, update, if_pos hk, bind_prob, sample, g]
    have hf' (j : ι) (k : Option ι) : 0 ≤ f j k := (error_nonneg ..).trans (hf j k r t)
    rw [he]
    refine budget_bound F hι hn (fun _ ↦ le_rfl) hf' hk r t g ?_
    intro i l hz hr ht m hm p hp
    apply (joined_error F h hk hz hr ht hm hp).trans
    simp only [zero_add]
    apply (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hf ..) (hf ..)) (hf ..)) (hf ..))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (hf' ..) (hf' ..)) (hf' ..)) (hf' ..))
  · simp [error, update, hk, budget, Valid, Plan.leaf hk]

end Rota.Girth.Four
