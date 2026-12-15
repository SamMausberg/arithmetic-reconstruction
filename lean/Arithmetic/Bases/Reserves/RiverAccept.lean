import Arithmetic.Bases.Reserves.RiverPick

/-! # Joint acceptance with a list of 27n donor cells -/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {ι : Type*} [Fintype ι] {n : ℕ} {D : Forest ι}

lemma Light.left (h : Light D) (hι : Fintype.card ι = n) (hn : 0 < n)
    (j : ι) (S : Set (ι × ι)) (hS : S.ncard = 27*n) :
    (sample S hn hS).avg (fun z ↦ hit (D j (some z.1)) z.2) ≤ 1/58 := by
  let f (i : Option ι) := cost (D j i) (fun _ ↦ 1)
  have hq : 19 * (∑ i, f i ^ 2) ≤ 4 * (n:ℝ) := by
    simpa [f,hι] using h.bound j (fun _ ↦ 1) (by simp)
  have ht : ∑ i, f (some i) ≤ ∑ i, f (some i)^2 + (n:ℝ)/4 := by
    have hx (i : ι) : f (some i) ≤ f (some i)^2 + 1/4 := by
      nlinarith only [sq_nonneg (f (some i) - 1/2)]
    have hh := sum_le_sum (s:=univ) (fun i _ ↦ hx i)
    rw [sum_add_distrib,sum_const,card_univ,hι,nsmul_eq_mul] at hh
    linarith
  have he : ∑ z : ι × ι, hit (D j (some z.1)) z.2 = ∑ i, f (some i) := by
    simp [Fintype.sum_prod_type,f,cost_eq]
  have hu := sample_all S hn hS _ (fun z ↦ hit_nonneg (D j (some z.1)) z.2)
  rw [he] at hu
  have hv := sum_some_le (fun i ↦ f i^2) (fun i ↦ sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [hu,ht,hv,hq,Nat.cast_nonneg (α:=ℝ) n]

lemma Light.right (h : Light D) (hι : Fintype.card ι = n) (hn : 0 < n)
    (j : ι) (S : Set (ι × ι)) (hS : S.ncard = 27*n) :
    (sample S hn hS).avg (fun z ↦ hit (D z.2 (some z.1)) j) ≤ 1/48 := by
  let f (z : ι × ι) := hit (D z.2 (some z.1)) j
  have ht : 90 * (∑ z, f z ^ 2) ≤ (n : ℝ) := by
    rw [Fintype.sum_prod_type,sum_comm,mul_sum]
    have he (l : ι) : 90 * (∑ i, hit (D l (some i)) j ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (sum_some_le (fun i ↦ hit (D l i) j ^ 2) (fun _ ↦ sq_nonneg _))
        (by norm_num : (0:ℝ) ≤ 90)).trans (h.mark l j)
    simpa only [f,sum_const,card_univ,hι,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) (fun l _ ↦ he l)
  have hu := sample_all S hn hS _ (fun z ↦ sq_nonneg (f z))
  have hv := mul_le_mul_of_nonneg_left (avg_sq_le (sample S hn hS) f)
    (by positivity : (0:ℝ) ≤ 27*n)
  have he : ((sample S hn hS).avg f)^2 ≤ 1/2430 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith only [ht,hu,hv]
  change (sample S hn hS).avg f ≤ _
  nlinarith only [he]

abbrev Attempt (ι : Type*) := (ι × ι) × Set ι × Set ι

def joint (D : Forest ι) (j : ι) (μ : Law (ι × ι)) : Law (Attempt ι) :=
  bindLaw μ fun z ↦ bindLaw (independent (D j (some z.1)) (D z.2 (some z.1)))
    (fun u ↦ pointLaw (z,u))

def fits (j : ι) (S : Set (ι × ι)) (t : Attempt ι) := t.1 ∈ S ∧ Compatible j t.1.2 t.2

def merge (t : Attempt ι) : Set ι := combine t.1.2 t.2

lemma joint_avg (D : Forest ι) (j : ι) (μ : Law (ι × ι)) (f : Attempt ι → ℝ) :
    (joint D j μ).avg f =
      μ.avg (fun z ↦ (independent (D j (some z.1)) (D z.2 (some z.1))).avg
          (fun u ↦ f (z,u))) := by
  simp only [joint,bind_avg,point_avg]

lemma Light.accept (h : Light D) (hι : Fintype.card ι = n) (hn : 0 < n)
    (j : ι) (S : Set (ι × ι)) (hS : S.ncard = 27*n) :
    3/4 ≤ (joint D j (sample S hn hS)).prob (fits j S) := by
  let μ := sample S hn hS
  let ν := joint D j μ
  let a (z : ι × ι) := hit (D j (some z.1)) z.2
  let b (z : ι × ι) := hit (D z.2 (some z.1)) j
  let f (z : ι × ι) :=
    (independent (D j (some z.1)) (D z.2 (some z.1))).prob
      (fun u ↦ ¬ fits j S (z,u))
  have hf : ν.prob (fun t ↦ ¬ fits j S t) = μ.avg f := joint_avg _ _ _ _
  have he (z : ι × ι) (hz : z ∈ S) : f z ≤ a z + (b z + 4/19) := by
    simpa only [f,a,b,fits,hz,true_and] using h.clash j z.2 (some z.1)
  have hu : μ.avg f ≤ μ.avg (fun z ↦ a z + (b z + 4/19)) := by
    unfold Law.avg
    apply sum_le_sum
    intro z _
    by_cases hz : z ∈ S
    · exact mul_le_mul_of_nonneg_left (he z hz) (μ.nonneg z)
    simp [μ,sample,hz]
  rw [Law.avg_add,Law.avg_add,Law.avg_const] at hu
  rw [prob_compl] at hf
  change 3/4 ≤ ν.prob (fits j S)
  have ha : μ.avg a ≤ 1/58 := h.left hι hn j S hS
  have hb : μ.avg b ≤ 1/48 := h.right hι hn j S hS
  linarith only [hf,hu,ha,hb]

end Rota.Girth.River
