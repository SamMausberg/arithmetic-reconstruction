import Arithmetic.Readers.StorageGiniSum

/-!
For a finite alphabet, the loss in normalized Shannon entropy
controls the squared distance from the uniform law. The homogeneous
form below includes subprobabilities and the zero vector.
-/
noncomputable section
open Real
open scoped Classical
namespace ExactStorage

variable {A : Type*} [Fintype A]

def width (A : Type*) [Fintype A] := (qsize A - 1) / qsize A

def bias (s : A → ℝ) (a : A) := s a - mass s / qsize A

def bSq (s : A → ℝ) := ∑ a, bias s a ^ 2

def rateEnt (s : A → ℝ) := ent s / log (qsize A)

def debit (s : A → ℝ) := mass s - rateEnt s

lemma bSq_nonneg (s : A → ℝ) : 0 ≤ bSq s :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma bSq_mul (r : ℝ) (s : A → ℝ) :
    bSq (fun a => r * s a) = r^2 * bSq s := by
  simp only [bSq,bias,mass_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma rateEnt_mul (r : ℝ) (s : A → ℝ) :
    rateEnt (fun a => r * s a) = r * rateEnt s := by
  rw [rateEnt,ent_mul,mul_div_assoc,rateEnt]

variable [Nontrivial A]

lemma width_pos : 0 < width A := div_pos (sub_pos.mpr qsize_gt) qsize_pos

lemma rateEnt_nonneg {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) : 0 ≤ rateEnt s :=
  div_nonneg (ent_nonneg nn) qlog_pos.le

lemma debit_nonneg {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) : 0 ≤ debit s :=
  sub_nonneg.mpr ((div_le_iff₀ qlog_pos).mpr (ent_le_card nn))

lemma bSq_formula (s : A → ℝ) :
    bSq s = (∑ a, s a ^ 2) - mass s ^ 2 / qsize A := by
  simp only [bSq,bias,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum]
  change (∑ a, s a ^ 2) - 2 * mass s * (mass s / qsize A) +
    qsize A * (mass s / qsize A) ^ 2 = _
  have q : 0 < qsize A := qsize_pos
  field_simp
  ring

lemma bSq_bound {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) (h : mass s ≤ 1) :
    bSq s ≤ width A * mass s := by
  have a : (∑ i, s i ^ 2) ≤ mass s ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => nn i)
  calc
    bSq s ≤ mass s ^ 2 - mass s ^ 2 / qsize A := by
      rw [bSq_formula]
      exact sub_le_sub a le_rfl
    _ = width A * mass s ^ 2 := by
      have q : 0 < qsize A := qsize_pos
      rw [width]
      field_simp
    _ ≤ width A * mass s :=
      mul_le_mul_of_nonneg_left (by nlinarith [mass_nonneg nn]) width_pos.le

lemma gini_scaled {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) (h : mass s = qsize A) :
    2 * bSq s ≤ 3 * width A * mass s * debit s := by
  have p := gRem_mass s nn h
  have q : 0 < qsize A := qsize_pos
  have l : 0 < log (qsize A) := qlog_pos
  simp only [bSq,bias,debit,rateEnt,h,div_self q.ne',width]
  field_simp
  linarith only [p]

theorem gini {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) :
    2 * bSq s ≤ 3 * width A * mass s * debit s := by
  rcases (mass_nonneg nn).eq_or_lt with z|p
  · have h := (mass_zero_iff nn).mp z.symm
    simp [bSq,bias,mass,h]
  let r := qsize A / mass s
  have rp : 0 < r := div_pos qsize_pos p
  have m : mass (fun a => r * s a) = qsize A := by
    rw [mass_mul]
    exact div_mul_cancel₀ _ p.ne'
  have b := gini_scaled (fun a => mul_nonneg rp.le (nn a)) m
  rw [bSq_mul,debit,mass_mul,rateEnt_mul] at b
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
  unfold debit
  linarith only [b]

lemma gini_unit {s : A → ℝ} (nn : ∀ a, 0 ≤ s a) (h : mass s ≤ 1) :
    2 * bSq s ≤ 3 * width A * debit s := by
  apply (gini nn).trans
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) width_pos.le) h) (debit_nonneg nn)

end ExactStorage
end
