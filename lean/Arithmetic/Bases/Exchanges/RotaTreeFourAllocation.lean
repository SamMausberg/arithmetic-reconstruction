import Arithmetic.Bases.Exchanges.RotaTreeFourIteration

/-!
# Allocation of four-child request trees

Iterate a finite distribution until every request has probability greater
than one half of an executable footprint. Its expected size is at most
√n/40, so there is an executable footprint of size at most n/1000.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree
variable {ι : Type*} [Fintype ι] {D : Forest ι} {n : ℕ}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}

private def initial (ι : Type*) [Fintype ι] : Forest ι := fun _ _ _ _ ↦ pointLaw ∅

private lemma initial_small (ι : Type*) [Fintype ι] : Small (initial ι) := by
  intro w _
  refine ⟨fun _ _ ↦ 0,?_,?_⟩
  · simp [initial,cost,expense]
  intro j
  simpa using sum_nonneg (s := univ) (f := fun i ↦ w i ^ 2) (fun _ _ ↦ sq_nonneg _)

private lemma initial_bounded (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (R : Routes ι) : Bounded Flag L R (initial ι) (Fintype.card (Option ι)) := by
  refine ⟨fun _ _ ↦ 1,?_,?_⟩
  · intro j k r t
    simp only [error,initial,point_prob]
    exact bit_le_one _
  · simp

lemma exists_good (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n) :
    ∃ (D : Forest ι) (b : ℝ), Small D ∧ Bounded Flag L R D b ∧ b < 1/2 := by
  by_contra! hbad
  let B : ℝ := Fintype.card (Option ι)
  have h (m : ℕ) : ∃ (D : Forest ι) (b : ℝ), Small D ∧ Bounded Flag L R D b ∧
      4 * b + m ≤ 4 * B := by
    induction m with
    | zero => exact ⟨_,_,initial_small ι,initial_bounded Flag L R,by simp [B]⟩
    | succ m ih =>
      obtain ⟨D,b,hs,he,hu⟩ := ih
      have hb := hbad D b hs he
      refine ⟨_,_,update_small F hι hn hs,update_error F hι hn hs (by linarith) he,?_⟩
      rw [Nat.cast_succ]
      linarith only [hu,hb]
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * B)
  obtain ⟨D,b,hs,he,hu⟩ := h m
  linarith only [hm,hu,hbad D b hs he]

lemma exists_plan (hι : Fintype.card ι = n) (hn : 100000000 ≤ n)
    (hs : Small D) {b : ℝ} (hb : Bounded Flag L R D b) (he : b < 1/2)
    (j : ι) (k : Option ι) (r t : ι) :
    ∃ E : Set ι, Plan Flag L R j k r t E ∧ j ∉ E ∧ 1000*E.ncard ≤ n := by
  let μ := D j k r t
  have hp : 1/2 < μ.prob (Valid Flag L R j k r t) := by
    have hu : μ.prob (fun E ↦ ¬ Valid Flag L R j k r t E) < 1/2 :=
      (hb.single j k r t).trans_lt he
    rw [prob_compl] at hu
    linarith
  have he : 1600 * cost μ (fun _ ↦ 1) ^ 2 ≤ (n:ℝ) := by
    simpa [hι] using hs.single j k r t (fun _ ↦ 1) (fun _ ↦ by norm_num)
  by_contra hnone
  have hbound (E : Set ι) : bit (Valid Flag L R j k r t E) * (n:ℝ) ≤
      expense (fun _ ↦ 1) E * 1000 := by
    rw [expense_one]
    by_cases hv : Valid Flag L R j k r t E
    · have hl : n < 1000*E.ncard := lt_of_not_ge fun h ↦ hnone ⟨E,hv.1,hv.2,h⟩
      rw [bit_of_true hv, one_mul, mul_comm]
      exact_mod_cast hl.le
    rw [bit_of_false hv, zero_mul]
    positivity
  have hu := μ.avg_mono hbound
  rw [Law.avg_mul_const, Law.avg_mul_const] at hu
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (n:ℝ) / 2 < cost μ (fun _ ↦ 1) * 1000 := by
    change μ.prob (Valid Flag L R j k r t) * n ≤ cost μ (fun _ ↦ 1) * 1000 at hu
    linarith only [hu,mul_lt_mul_of_pos_right hp (show (0:ℝ) < n by linarith)]
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ n / 2 by positivity) hl.le 2
  nlinarith only [he, hsq, hn']

theorem allocation (ι : Type*) [Fintype ι] : Allocation ι := by
  intro n Flag L R hι hn F
  obtain ⟨D,b,hs,hb,he⟩ := exists_good F hι (by omega)
  exact exists_plan hι hn hs hb he

end Rota.Girth.Four
