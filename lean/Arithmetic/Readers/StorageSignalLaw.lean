import Arithmetic.Readers.StorageSignals

/-!
Conditional letter masses and entropy on cosets. The entropy loss
controls both the squared mean signal and the squared conditional mean.
-/
noncomputable section
open Real
open scoped Classical
namespace ExactStorage

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
variable [Fintype A]

def symbolRate (G : Submodule K V) (M : V → A) (P : V → Prop) :=
  mean (hcond G (stamped M P)) / log (qsize A)

def loss (G : Submodule K V) (M : V → A) (P : V → Prop) :=
  visits P - symbolRate G M P

variable (G : Submodule K V) (M : V → A) (P : V → Prop)

lemma mass_stamped (x : V) : mass (law G (stamped M P) x) = av G (ind P) x := by
  rw [mass_law]
  simp only [stamped_sum]

lemma mass_stamp_le (x : V) : mass (law G (stamped M P) x) ≤ 1 := by
  rw [mass_stamped]
  exact (av_mono (ind_le P) G x).trans_eq (av_const G 1 x)

lemma stamped_mean : mean (fun x => mass (law G (stamped M P) x)) = visits P := by
  simp only [mass_stamped,mean_av,visits]

lemma entropy_mean : mean (fun x => rateEnt (law G (stamped M P) x)) = symbolRate G M P := by
  simp only [symbolRate,rateEnt,div_eq_mul_inv,mean_mul']
  rfl

lemma debit_mean : mean (fun x => debit (law G (stamped M P) x)) = loss G M P := by
  simp only [debit,mean_sub,stamped_mean,entropy_mean,loss]

lemma av_signal (x : V) (a : A) :
    av G (signal M P a) x = bias (law G (stamped M P) x) a := by
  rw [show signal M P a = fun y => stamped M P a y - ind P y * (1/qsize A)
      from funext (signal_eq M P a), av_sub,av_mul',bias,mass_stamped,law]
  ring

lemma power_law :
    powerOn G (signal M P) = mean (fun x => bSq (law G (stamped M P) x)) := by
  rw [powerOn_eq]
  simp only [av_signal,bSq]

lemma signal_mean_bias :
    meanInner (signal M P) (signal M P) =
      bSq (law (⊤ : Submodule K V) (stamped M P) 0) := by
  have p (a : A) : mean (signal M P a) =
      bias (law (⊤ : Submodule K V) (stamped M P) 0) a := by
    rw [←av_signal,av_top]
  simp only [meanInner,bSq,p,pow_two]

variable [Nontrivial A]

lemma loss_nonneg : 0 ≤ loss G M P := by
  rw [←debit_mean]
  exact mean_nonneg (fun x => debit_nonneg (law_nonneg _ (stamped_nonneg _ _) x))

lemma loss_top_le :
    debit (law (⊤ : Submodule K V) (stamped M P) 0) ≤ loss G M P := by
  have h := av_hcond (show G ≤ ⊤ from le_top) (stamped_nonneg M P) 0
  rw [av_top] at h
  rw [loss,debit,mass_stamped,av_top]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right h qlog_pos.le)

lemma mean_debt_bound :
    2 * meanInner (signal M P) (signal M P) ≤ 3 * width A * visits P * loss G M P := by
  have h := gini (law_nonneg (⊤ : Submodule K V) (stamped_nonneg M P) 0)
  rw [mass_stamped,av_top] at h
  rw [signal_mean_bias (K:=K)]
  exact h.trans (mul_le_mul_of_nonneg_left (loss_top_le G M P)
    (mul_nonneg (mul_nonneg (by norm_num) width_pos.le) (visits_nonneg P)))

lemma weak_power : powerOn G (signal M P) ≤ width A * visits P := by
  rw [power_law,←stamped_mean G M P,←mean_mul]
  exact mean_mono (fun x => bSq_bound (law_nonneg _ (stamped_nonneg _ _) x)
    (mass_stamp_le G M P x))

lemma strong_power :
    2 * powerOn G (signal M P) ≤ 3 * width A * loss G M P := by
  rw [power_law,←debit_mean G M P,←mean_mul,←mean_mul]
  exact mean_mono (fun x => gini_unit (law_nonneg _ (stamped_nonneg _ _) x)
    (mass_stamp_le G M P x))

end ExactStorage
end
