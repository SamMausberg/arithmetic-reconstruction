import Arithmetic.Bases.Reserves.RiverJoin

/-! # Preserving both quadratic estimates -/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {ι : Type*} [Fintype ι] {n : ℕ} {D : Forest ι}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)}

def step (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n) (h : Light D) :
    Forest ι := fun j k ↦ if hk : Flag j k then
      choose D j (sample (L j k) hn (F.card j k hk)) (L j k)
        (h.accept hι hn j _ (F.card j k hk))
    else pointLaw ∅

lemma prices_sum (hι : Fintype.card ι = n) (j : ι) (w : ι → ℝ) (W : ℝ)
    (hW : ∀ l, ∑ k, cost (D l k) w ^ 2 ≤ W) :
    ∑ z, prices D j w z ≤ 2 * (n:ℝ) * W := by
  have he := pair_sum hι (fun l k ↦ cost (D l k) w ^ 2) (fun _ _ ↦ sq_nonneg _) j
  have hh : (∑ l, ∑ k, cost (D l k) w ^ 2) ≤ n * W := by
    simpa only [sum_const,card_univ,hι,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun l _ ↦ hW l)
  unfold prices
  linarith only [he,hh,mul_le_mul_of_nonneg_left (hW j) (Nat.cast_nonneg (α:=ℝ) n)]

lemma step_cost (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Light D) (j : ι) (w : ι → ℝ) (hw : ∀ q, 0 ≤ w q) :
    19 * (∑ k, cost (step F hι hn h j k) w ^ 2) ≤ 4 * ∑ q, w q ^ 2 := by
  let W := ∑ q, w q ^ 2
  let g (z : ι × ι) := 24 * w z.2 ^ 2 + 64 * prices D j w z
  let f (k : Option ι) := 9 * cost (step F hι hn h j k) w ^ 2
  have hg (z : ι × ι) : 0 ≤ g z := by unfold g prices; positivity
  have h₀ (k : Option ι) (hk : ¬ Flag j k) : f k = 0 := by
    simp [f,step,hk,cost,expense]
  have h₁ (k : Option ι) (hk : Flag j k) : f k ≤
      (sample (L j k) hn (F.card j k hk)).avg g := by
    have hu := (choose_cost j _ _
      (h.accept hι hn j _ (F.card j k hk)) w hw).1
    simp only [f,step,dif_pos hk,g,Law.avg_add]
    simpa only [mul_comm (24:ℝ),mul_comm (64:ℝ),Law.avg_mul_const] using hu
  have hu := F.aggregate hn j f g hg h₀ h₁
  have hv := prices_sum (D:=D) hι j w (4*W/19)
    (fun l ↦ by unfold W; linarith only [h.bound l w hw])
  have he : (∑ z : ι × ι, w z.2 ^ 2) = (n:ℝ)*W := by
    simp [Fintype.sum_prod_type, W, hι]
  unfold f g at hu
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,he] at hu
  change 19 * _ ≤ 4 * W
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [hu,hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (show 0 ≤ W from sum_nonneg (fun _ _ ↦ sq_nonneg _))]

def wn (q r : ι) := bit (r = q)

lemma cost_wn (μ : Law (Set ι)) (q : ι) : cost μ (wn q) = hit μ q := by
  simp [cost_eq,wn,bit]

lemma hit_total (hι : Fintype.card ι = n) (q : ι) :
    ∑ z : ι × ι, wn q z.2 = (n:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [wn,bit,hι]

lemma step_mark (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Light D) (j q : ι) :
    90 * (∑ k, hit (step F hι hn h j k) q ^ 2) ≤ 1 := by
  let r (k : Option ι) := if hk : Flag j k then
    (sample (L j k) hn (F.card j k hk)).avg (fun z ↦ wn q z.2)
    else 0
  have hr (k : Option ι) : 0 ≤ r k := by
    unfold r
    split
    · exact avg_nonneg _ (fun _ ↦ bit_nonneg _)
    exact le_rfl
  have hs : 27 * (∑ k, r k) ≤ 1 := by
    have hy := F.aggregate hn j r (fun z ↦ wn q z.2) (fun _ ↦ bit_nonneg _)
      (fun k hk ↦ by simp [r,hk]) (fun k hk ↦ by simp [r,hk])
    rw [hit_total hι] at hy
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith only [hy]
  have hsq : 729 * (∑ k, r k ^ 2) ≤ 1 := by
    have he (k : Option ι) : 27 * r k ^ 2 ≤ r k := by
      have hl := single_le_sum (f:=r) (fun k _ ↦ hr k) (mem_univ k)
      have ht : 27*r k ≤ 1 := by linarith only [hl,hs]
      nlinarith only [mul_le_mul_of_nonneg_right ht (hr k)]
    have hh := sum_le_sum (s:=univ) (fun k _ ↦ he k)
    rw [← mul_sum] at hh
    linarith only [hh,hs]
  let f (k : Option ι) := 9 * hit (step F hι hn h j k) q ^ 2 - 32 * r k ^ 2
  let g (z : ι × ι) := 64 * prices D j (wn q) z
  have hg (z : ι × ι) : 0 ≤ g z := by unfold g prices; positivity
  have h₀ (k : Option ι) (hk : ¬ Flag j k) : f k = 0 := by
    simp [f,step,hk,hit,r]
  have h₁ (k : Option ι) (hk : Flag j k) : f k ≤
      (sample (L j k) hn (F.card j k hk)).avg g := by
    have hu := (choose_cost j _ _
      (h.accept hι hn j _ (F.card j k hk)) (wn q) (fun _ ↦ bit_nonneg _)).2
    rw [cost_wn] at hu
    simp only [f,r,step,dif_pos hk,g,mul_comm (64:ℝ),Law.avg_mul_const]
    linarith only [hu]
  have hu := F.aggregate hn j f g hg h₀ h₁
  have hv := prices_sum (D:=D) hι j (wn q) (1/90)
    (fun l ↦ by simp only [cost_wn]; linarith only [h.mark l q])
  unfold f g at hu
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

lemma Light.step (h : Light D) (F : Lists n Flag L)
    (hι : Fintype.card ι = n) (hn : 0 < n) : Light (River.step F hι hn h) :=
  ⟨step_cost F hι hn h, step_mark F hι hn h⟩

end Rota.Girth.River
