import Arithmetic.Bases.RepeatedPoints.RotaFullScale
import Mathlib.Algebra.BigOperators.Field

/-! Correcting the column sums of a fractional assignment. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Rows which can carry a transfer between two columns. -/
def bridge (w : I → S → ℝ) (s t : S) : Set I :=
  {i | 0 < w i s ∧ 0 < w i t}

/-- The transfer vector of total mass one, distributed over all usable rows. -/
def share (w : I → S → ℝ) (s t : S) (i : I) : ℝ :=
  bit (i ∈ bridge w s t) / (bridge w s t).ncard

omit [Fintype I] [Fintype S] in
lemma share_comm (w : I → S → ℝ) (s t : S) (i : I) :
    share w s t i = share w t s i := by
  have h : bridge w s t = bridge w t s := by ext; simp [bridge, and_comm]
  rw [share, share, h]

omit [Fintype S] in
lemma share_sum (w : I → S → ℝ) (s t : S) (h : 0 < ((bridge w s t).ncard:ℝ)) :
    ∑ i, share w s t i = 1 := by
  have hb := bit_sum (univ : Set I) (· ∈ bridge w s t)
  simp at hb
  simp only [share, ← Finset.sum_div, hb, div_self h.ne']

omit [Fintype I] [Fintype S] in
lemma share_bound (w : I → S → ℝ) (s t : S) (i : I)
    {a : ℝ} (ha : 0 < a) (h : a ≤ ((bridge w s t).ncard:ℝ)) :
    |share w s t i| ≤ 1/a := by
  have h₀ := bit_nonneg (i ∈ bridge w s t)
  rw [share, abs_of_nonneg (div_nonneg h₀ (ha.le.trans h))]
  exact div_le_div₀ zero_le_one (bit_le_one _) ha h

private lemma transfer_exists (w : I → S → ℝ) (J : Set S) (d : S → ℝ)
    (hJ : 0 < (J.ncard:ℝ)) (h0 : ∑ s ∈ J.toFinset, d s = 0)
    (hz : ∀ s ∉ J, d s = 0)
    (e a : ℝ) (he : 0 ≤ e) (ha : 0 < a)
    (hbound : ∀ s ∈ J, |d s| ≤ e * a)
    (hav : ∀ s ∈ J, ∀ t ∈ J, a ≤ ((bridge w s t).ncard:ℝ)) :
    ∃ u : I → S → ℝ, (∀ i, ∑ s, u i s = 0) ∧ (∀ s, ∑ i, u i s = d s) ∧
      (∀ i s, |u i s| ≤ 2*e) ∧ (∀ i s, w i s ≤ 0 → u i s = 0) := by
  let v (i : I) (s t : S) := ((d s - d t) * share w s t i)
  let u (i : I) (s : S) := if s ∈ J then (∑ t ∈ J.toFinset, v i s t) / J.ncard else 0
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i
    have h : ∑ s ∈ J.toFinset, ∑ t ∈ J.toFinset, v i s t = 0 := by
      have heq : ∑ s ∈ J.toFinset, ∑ t ∈ J.toFinset, v i s t =
          -(∑ s ∈ J.toFinset, ∑ t ∈ J.toFinset, v i s t) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp [v]
        rw [share_comm w t s]
        ring
      linarith only [heq]
    change ∑ s, (if s ∈ J then (∑ t ∈ J.toFinset, v i s t) / J.ncard else 0) = 0
    have hh : Finset.univ.filter (· ∈ J) = J.toFinset := by ext; simp
    rw [← Finset.sum_filter, hh, ← Finset.sum_div, h, zero_div]
  · intro s
    by_cases hs : s ∈ J
    · have hv (t : S) (ht : t ∈ J.toFinset) : ∑ i, v i s t = d s - d t := by
        simp only [v, ← Finset.mul_sum, share_sum w s t
          (ha.trans_le (hav s hs t (mem_toFinset.mp ht))), mul_one]
      simp only [u, if_pos hs, ← Finset.sum_div]
      rw [Finset.sum_comm, Finset.sum_congr rfl hv, Finset.sum_sub_distrib, h0,
        sub_zero, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      exact mul_div_cancel_left₀ _ hJ.ne'
    simp [u,hs,hz s hs]
  · intro i s
    by_cases hs : s ∈ J
    · have hv (t : S) (ht : t ∈ J.toFinset) : |v i s t| ≤ 2*e := by
        have ht' := mem_toFinset.mp ht
        have hd := (abs_sub _ _).trans (add_le_add (hbound s hs) (hbound t ht'))
        dsimp [v]
        rw [abs_mul]
        refine (mul_le_mul hd (share_bound w s t i ha (hav s hs t ht'))
          (abs_nonneg _) (by positivity)).trans ?_
        field_simp
        linarith only
      simp only [u, if_pos hs, abs_div, abs_of_pos hJ]
      apply (div_le_iff₀ hJ).mpr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
    simp [u,hs,he]
  · intro i s hi
    have hv (t : S) : v i s t = 0 := by
      have hn : i ∉ bridge w s t := fun h ↦ hi.not_gt h.1
      simp [v,share,hn]
    simp [u,hv]

/-- Small errors in the desired column sums are correctable by distributing
each pairwise transfer over all rows allowing both columns. -/
theorem correct (w : I → S → ℝ) (J : Set S) (target : S → ℝ)
    (hJ : 0 < (J.ncard:ℝ))
    (htot : ∑ s ∈ J.toFinset, target s = ∑ s ∈ J.toFinset, ∑ i, w i s)
    (hz : ∀ s ∉ J, target s = ∑ i, w i s)
    (e a : ℝ) (he : 0 ≤ e) (ha : 0 < a)
    (hbound : ∀ s ∈ J, |target s - ∑ i, w i s| ≤ e * a)
    (hav : ∀ s ∈ J, ∀ t ∈ J, a ≤ ((bridge w s t).ncard:ℝ)) :
    ∃ w' : I → S → ℝ, (∀ i, ∑ s, w' i s = ∑ s, w i s) ∧ (∀ s, ∑ i, w' i s = target s) ∧
      (∀ i s, |w' i s - w i s| ≤ 2*e) ∧ (∀ i s, w i s ≤ 0 → w' i s = w i s) := by
  obtain ⟨u,hr,hc,hb,hz⟩ := transfer_exists w J (fun s ↦ target s - ∑ i, w i s)
    hJ (by rw [Finset.sum_sub_distrib, htot, sub_self])
    (fun s hs ↦ sub_eq_zero.mpr (hz s hs)) e a he ha hbound hav
  exact ⟨fun i s ↦ w i s + u i s, fun i ↦ by rw [Finset.sum_add_distrib,hr,add_zero],
    fun s ↦ by rw [Finset.sum_add_distrib,hc,add_sub_cancel],
    fun i s ↦ by simpa only [add_sub_cancel_left] using hb i s,
    fun i s hi ↦ by simp only [hz i s hi,add_zero]⟩

end Rota.Full
