import Arithmetic.Readers.StorageMean

/-!
Second moments on finite uniform sample spaces. Conditional averages on
a common coset determine cross moments. Conditional averages on two
cosets with trivial common quotient are orthogonal after centering.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V I : Type*} [Fintype V]

def moment (f g : V → ℝ) := mean (fun x => f x * g x)

lemma moment_comm (f g : V → ℝ) : moment f g = moment g f := by
  unfold moment
  exact congrArg mean (funext (fun _ => mul_comm _ _))

lemma moment_nonneg (f : V → ℝ) : 0 ≤ moment f f :=
  mean_nonneg (fun _ => mul_self_nonneg _)

lemma moment_sub (f g : V → ℝ) :
    moment (fun x => f x - g x) (fun x => f x - g x) =
      moment f f - 2*moment f g + moment g g := by
  have p := moment_comm g f
  unfold moment at *
  simp only [sub_mul,mul_sub,mean_sub]
  linarith only [p]

lemma two_moment (f g : V → ℝ) :
    2 * moment f g ≤ moment f f + moment g g := by
  have p := moment_nonneg (fun x => f x - g x)
  rw [moment_sub] at p
  linarith only [p]

lemma moment_sum [Fintype I] (f : V → ℝ) (g : I → V → ℝ) :
    moment f (fun x => ∑ i, g i x) = ∑ i, moment f (g i) := by
  unfold moment
  simp only [Finset.mul_sum]
  exact mean_sum (fun i x => f x * g i x)

lemma moment_zero (f : V → ℝ) : moment f (fun _ => 0) = 0 := by
  simp [moment,mean]

lemma bessel_core [Fintype I] (f : V → ℝ) (g : I → V → ℝ)
    (self : ∀ i, moment f (g i) = moment (g i) (g i))
    (orth : ∀ i j, i ≠ j → moment (g i) (g j) = 0) :
    (∑ i, moment (g i) (g i)) ≤ moment f f := by
  let t := fun x => ∑ i, g i x
  have a : moment f t = ∑ i, moment (g i) (g i) := by
    rw [show t = fun x => ∑ i, g i x from rfl,moment_sum]
    simp only [self]
  have b : moment t t = ∑ i, moment (g i) (g i) := by
    unfold t
    rw [moment_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [moment_comm,moment_sum,Fintype.sum_eq_single i]
    exact fun j h => orth i j (Ne.symm h)
  linarith only [two_moment f t,a,b]

variable [Field K] [AddCommGroup V] [Module K V]
variable {L M : Submodule K V} {f g : V → ℝ}

lemma av_top (f : V → ℝ) (x : V) : av (⊤ : Submodule K V) f x = mean f := by
  have h : av (⊤ : Submodule K V) f = fun _ => av (⊤ : Submodule K V) f x :=
    funext (fun y => av_fixed _ f y x Submodule.mem_top)
  have p := mean_av (⊤ : Submodule K V) f
  rw [h,mean_const] at p
  exact p

lemma Fixed.moment_av (hg : Fixed L g) (f : V → ℝ) :
    moment (av L f) g = moment f g := by
  have p := mean_av L (fun x => f x * g x)
  rw [show av L (fun x => f x * g x) = fun x => av L f x * g x from
    funext (hg.mul_av f)] at p
  exact p

lemma moment_indep (hf : Fixed L f) (hg : Fixed M g) (h : L ⊔ M = ⊤) :
    moment f g = mean f * mean g := by
  have p := av_indep hf hg h 0
  simp only [av_top] at p
  exact p

lemma moment_common (hf : Fixed L f) (hg : Fixed M g) :
    moment (av (L ⊔ M) f) (av (L ⊔ M) g) = moment f g := by
  rw [moment_comm,(av_fixed (L ⊔ M) f).moment_av g,moment_comm,hf.av_sup,hg.moment_av]

def centered (L : Submodule K V) (f : V → ℝ) (x : V) := av L f x - mean f

lemma centered_fixed (L : Submodule K V) (f : V → ℝ) : Fixed L (centered L f) :=
  (av_fixed L f).comp (fun t => t - mean f)

lemma mean_centered (L : Submodule K V) (f : V → ℝ) : mean (centered L f) = 0 := by
  unfold centered
  rw [mean_sub,mean_av,mean_const,sub_self]

lemma centered_cross (L : Submodule K V) (f g : V → ℝ) :
    moment (centered L f) (centered L g) =
      moment (av L f) (av L g) - mean f * mean g := by
  simp only [moment,centered,sub_mul,mul_sub,mean_sub,mean_mul,mean_mul',mean_av,mean_const]
  ring

lemma centered_orth (h : L ⊔ M = ⊤) (f g : V → ℝ) :
    moment (centered L f) (centered M g) = 0 := by
  rw [moment_indep (centered_fixed _ _) (centered_fixed _ _) h,mean_centered,zero_mul]

lemma centered_self (L : Submodule K V) (f : V → ℝ) :
    moment f (centered L f) = moment (centered L f) (centered L f) := by
  rw [← (centered_fixed L f).moment_av f]
  have c := mean_centered L f
  conv_rhs => lhs; unfold centered
  unfold moment
  simp only [sub_mul,mean_sub,mean_mul,c,mul_zero,sub_zero]

end ExactStorage
end
