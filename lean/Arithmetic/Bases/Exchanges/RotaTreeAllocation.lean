import Arithmetic.Bases.Exchanges.RotaTreeIteration

/-!
# Existence of small disjoint request trees

The initial laws may produce incomplete trees. Until the total bad mass is
below one half, each update removes at least one unit of twice that mass.
At the stopping point the expected size of each footprint is small enough
to obtain a valid, small tree at every specified vertex.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
namespace Tree
open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ} {Flag : ι → Option ι → Prop}
    {L : ι → Option ι → Set (ι × ι)}

private def initial (ι : Type*) [Fintype ι] : Forest ι := fun _ _ ↦ pointLaw ∅

private lemma initial_small (ι : Type*) [Fintype ι] : Small (initial ι) := by
  intro j w _
  simpa [initial, cost, expense] using
    sum_nonneg (s := univ) (f := fun i ↦ w i ^ 2) (fun _ _ ↦ sq_nonneg _)

lemma exists_good (F : Fan n Flag L) (hι : Fintype.card ι = n) (hn : 0 < n) :
    ∃ D : Forest ι, Small D ∧ totalError Flag L D < 1/2 := by
  by_contra! hbad
  have h (m : ℕ) : ∃ D : Forest ι, Small D ∧
      2 * totalError Flag L D + m ≤ 2 * totalError Flag L (initial ι) := by
    induction m with
    | zero => exact ⟨_,initial_small ι, by simp⟩
    | succ m ih =>
      obtain ⟨D,hs,hu⟩ := ih
      have hs' := update_small F hι hn hs
      refine ⟨_,hs',?_⟩
      rw [Nat.cast_succ]
      linarith only [hu, update_error F hι hn hs, hbad _ hs']
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * totalError Flag L (initial ι))
  obtain ⟨D,_,hu⟩ := h m
  linarith only [hm,hu,total_nonneg Flag L D]

lemma exists_plan (hι : Fintype.card ι = n) (hn : 100000 ≤ n) {D : Forest ι}
    (hs : Small D) (he : totalError Flag L D < 1/2) (j : ι) (k : Option ι) :
    ∃ E : Set ι, Plan Flag L j k E ∧ j ∉ E ∧ 1000*E.ncard ≤ n := by
  let μ := D j k
  have hp : 1/2 < μ.prob (Valid Flag L j k) := by
    have hu : μ.prob (fun E ↦ ¬ Valid Flag L j k E) < 1/2 :=
      (error_le_total Flag L D j k).trans_lt he
    rw [prob_compl] at hu
    linarith
  have he : 64 * cost μ (fun _ ↦ 1) ^ 2 ≤ (n:ℝ) := by
    simpa [hι] using hs.single j k (fun _ ↦ 1) (fun _ ↦ by norm_num)
  by_contra hnone
  have hbound (E : Set ι) : bit (Valid Flag L j k E) * (n:ℝ) ≤
      expense (fun _ ↦ 1) E * 1000 := by
    rw [expense_one]
    by_cases hv : Valid Flag L j k E
    · have hl : n < 1000*E.ncard := lt_of_not_ge fun h ↦ hnone ⟨E,hv.1,hv.2,h⟩
      rw [bit_of_true hv, one_mul, mul_comm]
      exact_mod_cast hl.le
    rw [bit_of_false hv, zero_mul]
    positivity
  have hu := μ.avg_mono hbound
  rw [Law.avg_mul_const, Law.avg_mul_const] at hu
  have hn' : (100000:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (n:ℝ) / 2 < cost μ (fun _ ↦ 1) * 1000 := by
    change μ.prob (Valid Flag L j k) * n ≤ cost μ (fun _ ↦ 1) * 1000 at hu
    linarith only [hu,mul_lt_mul_of_pos_right hp (show (0:ℝ) < n by linarith)]
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ n / 2 by positivity) hl.le 2
  nlinarith only [he, hsq, hn']

end Tree

theorem allocation (ι : Type*) [Fintype ι] : Allocation ι := by
  intro n Flag L hι hn F
  obtain ⟨D,hs,he⟩ := Tree.exists_good F hι (by omega)
  exact Tree.exists_plan hι hn hs he

end Rota.Girth
