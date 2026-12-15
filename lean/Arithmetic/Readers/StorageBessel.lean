import Arithmetic.Readers.StorageMoments

/-!
A finite-vector version of the projection bound. The ambient projection
is any observation containing every active common observation.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V I A : Type*} [Fintype V] [Fintype A]

def crossEnergy (F G : A → V → ℝ) := ∑ a, moment (F a) (G a)
def meanInner (F G : A → V → ℝ) := ∑ a, mean (F a) * mean (G a)

lemma crossEnergy_eq (F G : A → V → ℝ) :
    crossEnergy F G = mean (fun x => ∑ a, F a x * G a x) :=
  (mean_sum (fun a x => F a x * G a x)).symm

variable [Field K] [AddCommGroup V] [Module K V]

def powerOn (L : Submodule K V) (F : A → V → ℝ) :=
  ∑ a, moment (av L (F a)) (av L (F a))

def centeredPower (L : Submodule K V) (F : A → V → ℝ) :=
  ∑ a, moment (centered L (F a)) (centered L (F a))

def appliedPower (p : Prop) (L : Submodule K V) (F : A → V → ℝ) :=
  if p then centeredPower L F else 0

lemma powerOn_eq (L : Submodule K V) (F : A → V → ℝ) :
    powerOn L F = mean (fun x => ∑ a, (av L (F a) x)^2) := by
  simp only [pow_two]
  exact (mean_sum (fun a x => av L (F a) x * av L (F a) x)).symm

lemma centeredPower_nonneg (L : Submodule K V) (F : A → V → ℝ) :
    0 ≤ centeredPower L F :=
  Finset.sum_nonneg (fun _ _ => moment_nonneg _)

lemma appliedPower_nonneg (p : Prop) (L : Submodule K V) (F : A → V → ℝ) :
    0 ≤ appliedPower p L F := by
  unfold appliedPower
  split
  · exact centeredPower_nonneg _ _
  · exact le_rfl

lemma shared_bound {L M : Submodule K V} {F G : A → V → ℝ}
    (hf : ∀ a, Fixed L (F a)) (hg : ∀ a, Fixed M (G a)) :
    2 * crossEnergy F G ≤ 2 * meanInner F G +
      centeredPower (L ⊔ M) F + centeredPower (M ⊔ L) G := by
  unfold crossEnergy meanInner centeredPower
  rw [sup_comm M L]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have p := two_moment (centered (L ⊔ M) (F a)) (centered (L ⊔ M) (G a))
  rw [centered_cross,moment_common (hf a) (hg a)] at p
  linarith only [p]

variable [Fintype I]

omit [Fintype A] in
lemma bessel_scalar (p : I → Prop) (L : I → Submodule K V) (G : Submodule K V)
    (contains : ∀ i, p i → G ≤ L i)
    (pairs : ∀ i j, p i → p j → i ≠ j → L i ⊔ L j = ⊤)
    (f : V → ℝ) :
    (∑ i, if p i then moment (centered (L i) f) (centered (L i) f) else 0) ≤
      moment (av G f) (av G f) := by
  let g := fun i => if p i then centered (L i) f else fun _ => 0
  have a (i : I) : moment (av G f) (g i) = moment (g i) (g i) := by
    by_cases h : p i
    · rw [show g i = centered (L i) f from if_pos h,
        ((centered_fixed (L i) f).mono (contains i h)).moment_av,centered_self]
    · simp [g,h,moment_zero]
  have b (i j : I) (ne : i ≠ j) : moment (g i) (g j) = 0 := by
    by_cases hj : p j
    · by_cases hi : p i
      · simpa only [g,if_pos hi,if_pos hj] using centered_orth (pairs i j hi hj ne) f f
      · rw [moment_comm]
        simp [g,hi,moment_zero]
    · simp [g,hj,moment_zero]
  apply le_trans _ (bessel_core (av G f) g a b)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : p i <;> simp [g,h,moment_zero]

lemma bessel_vector (p : I → Prop) (L : I → Submodule K V) (G : Submodule K V)
    (contains : ∀ i, p i → G ≤ L i)
    (pairs : ∀ i j, p i → p j → i ≠ j → L i ⊔ L j = ⊤)
    (F : A → V → ℝ) :
    (∑ i, appliedPower (p i) (L i) F) ≤ powerOn G F := by
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun a _ =>
    bessel_scalar p L G contains pairs (F a))
  rw [Finset.sum_comm] at b
  apply le_trans _ b
  apply Finset.sum_le_sum
  intro i _
  by_cases h : p i <;> simp [appliedPower,centeredPower,h]

end ExactStorage
end
