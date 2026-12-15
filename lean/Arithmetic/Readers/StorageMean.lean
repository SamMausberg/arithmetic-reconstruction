import Arithmetic.Readers.StorageAverage

/-! The unconditioned mean on a finite sample space. -/
noncomputable section
namespace ExactStorage
open scoped Classical
variable {V I : Type*} [Fintype V]

def mean (f : V → ℝ) : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ x, f x

@[simp] lemma mean_const [Nonempty V] (r : ℝ) :
    mean (fun _ : V => r) = r := by
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Fintype.card_pos (α := V)).ne') _

lemma mean_add (f g : V → ℝ) :
    mean (fun y => f y + g y) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib,mul_add]

lemma mean_sub (f g : V → ℝ) :
    mean (fun y => f y - g y) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib,mul_sub]

lemma mean_mul (r : ℝ) (f : V → ℝ) :
    mean (fun y => r * f y) = r * mean f := by
  simp only [mean, ← Finset.mul_sum]
  ring

lemma mean_mul' (f : V → ℝ) (r : ℝ) :
    mean (fun y => f y * r) = mean f * r := by
  simp only [mean, ← Finset.sum_mul,mul_assoc]

lemma mean_sum [Fintype I] (f : I → V → ℝ) :
    mean (fun y => ∑ i, f i y) = ∑ i, mean (f i) := by
  simp only [mean, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mean_mono {f g : V → ℝ} (h : ∀ y, f y ≤ g y) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)

lemma mean_nonneg {f : V → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ mean f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => h y)

lemma mean_av {K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : Submodule K V) (f : V → ℝ) : mean (av L f) = mean f := by
  have step (u : L) : (∑ x, f (x+u)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (u : V)) f
  simp only [mean,av, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [step, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_pos L).ne']

end ExactStorage
end
