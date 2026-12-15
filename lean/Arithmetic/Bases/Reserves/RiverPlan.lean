import Arithmetic.Bases.Reserves.RiverNorm
import Arithmetic.Bases.Exchanges.RotaTreeIteration

/-! # Rapid convergence to valid request trees -/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {ι : Type*} [Fintype ι] {n : ℕ} {D : Forest ι}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)}

lemma step_error (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n)
    (h : Light D) : 10 * totalError Flag L (step F hι hn h) ≤ totalError Flag L D := by
  let f (j : ι) (k : Option ι) := error Flag L j k (D j k)
  have he (j : ι) :
      27 * (n:ℝ) * (3 * ∑ k, error Flag L j k (step F hι hn h j k)) ≤
        4 * ((n:ℝ) * (∑ k, f j k) + totalError Flag L D) := by
    let g (z : ι × ι) := 4 * (f j (some z.1) + f z.2 (some z.1))
    have hn' (z : ι × ι) : 0 ≤ g z :=
      mul_nonneg (by norm_num) (add_nonneg (error_nonneg ..) (error_nonneg ..))
    have hu := F.aggregate hn j
      (fun k ↦ 3 * error Flag L j k (step F hι hn h j k)) g hn'
      (fun k hk ↦ by simp [step,hk,error,Valid,Plan.leaf hk]) (fun k hk ↦ by
        simp only [step,dif_pos hk,g,mul_comm (4:ℝ),Law.avg_mul_const]
        have hh := F.error hk _ (h.accept hι hn j _ (F.card j k hk))
        simpa only [f,mul_comm (4:ℝ)] using hh)
    unfold g at hu
    rw [← mul_sum,← mul_sum] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (pair_sum hι f (fun _ _ ↦ error_nonneg ..) j)
      (by norm_num))
  have hu := sum_le_sum (s := univ) fun j _ ↦ he j
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, hι, nsmul_eq_mul] at hu
  change 27 * (n:ℝ) * (3 * totalError Flag L (step F hι hn h)) ≤
    4 * ((n:ℝ) * totalError Flag L D + (n:ℝ) * totalError Flag L D) at hu
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (total_nonneg Flag L (step F hι hn h))]

private def start (ι : Type*) [Fintype ι] : Forest ι := fun _ _ ↦ pointLaw ∅

private lemma start_light (ι : Type*) [Fintype ι] : Light (start ι) := by
  constructor
  · intro j w _
    simp [start, cost, expense]
    exact sum_nonneg (fun _ _ ↦ sq_nonneg _)
  · intro j q
    simp [start,hit]

lemma exists_good (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n) :
    ∃ D : Forest ι, Light D ∧ totalError Flag L D < 1/2 := by
  by_contra! hbad
  have h (m : ℕ) : ∃ D : Forest ι, Light D ∧
      2 * totalError Flag L D + m ≤ 2 * totalError Flag L (start ι) := by
    induction m with
    | zero => exact ⟨_,start_light ι, by simp⟩
    | succ m ih =>
      obtain ⟨D,hs,hu⟩ := ih
      have hs' := hs.step F hι hn
      refine ⟨_,hs',?_⟩
      rw [Nat.cast_succ]
      linarith only [hu, step_error F hι hn hs, hbad _ hs']
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * totalError Flag L (start ι))
  obtain ⟨D,_,hu⟩ := h m
  linarith only [hm,hu,total_nonneg Flag L D]

theorem Lists.plan (F : Lists n Flag L) (hι : Fintype.card ι = n) (hn : 64 ≤ n)
    (j : ι) (k : Option ι) :
    ∃ E : Set ι, Plan Flag L j k E ∧ j ∉ E ∧ 8*E.ncard ≤ n := by
  obtain ⟨D,hs,he⟩ := exists_good F hι (by omega)
  let μ := D j k
  have hp : 1/2 < μ.prob (Valid Flag L j k) := by
    have hu : μ.prob (fun E ↦ ¬ Valid Flag L j k E) < 1/2 :=
      (error_le_total Flag L D j k).trans_lt he
    rw [prob_compl] at hu
    linarith
  have hc : 19 * cost μ (fun _ ↦ 1) ^ 2 ≤ 4 * (n:ℝ) := by
    simpa [hι] using hs.one j k (fun _ ↦ 1) (fun _ ↦ by norm_num)
  by_contra hnone
  have hbound (E : Set ι) : bit (Valid Flag L j k E) * (n:ℝ) ≤
      expense (fun _ ↦ 1) E * 8 := by
    rw [expense_one]
    by_cases hv : Valid Flag L j k E
    · have hl : n < 8*E.ncard := lt_of_not_ge fun h ↦ hnone ⟨E,hv.1,hv.2,h⟩
      rw [bit_of_true hv, one_mul, mul_comm]
      exact_mod_cast hl.le
    rw [bit_of_false hv, zero_mul]
    positivity
  have hu := μ.avg_mono hbound
  rw [Law.avg_mul_const, Law.avg_mul_const] at hu
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (n:ℝ) / 2 < cost μ (fun _ ↦ 1) * 8 := by
    change μ.prob (Valid Flag L j k) * n ≤ cost μ (fun _ ↦ 1) * 8 at hu
    linarith only [hu,mul_lt_mul_of_pos_right hp (show (0:ℝ) < n by linarith)]
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ n / 2 by positivity) hl.le 2
  nlinarith only [hc, hsq, hn']

end Rota.Girth.River
