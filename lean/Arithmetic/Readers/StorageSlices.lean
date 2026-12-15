import Arithmetic.Readers.StorageSignalLaw

/-!
An event is sliced by a coset observation if on each coset it is
either kept intact or removed entirely. A sharpened projection estimate
charges only the loss in entropy of the surviving part.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

def Sliced (G : Submodule K V) (P Q : V → Prop) : Prop :=
  ∀ x, (∀ y, y-x ∈ G → P y = Q y) ∨ (∀ y, y-x ∈ G → ¬ Q y)

variable {G : Submodule K V} {P Q : V → Prop}

lemma Sliced.sub (h : Sliced G P Q) (x : V) (hq : Q x) : P x := by
  rcases h x with a|b
  · rw [a x (by simp)]
    exact hq
  · exact False.elim (b x (by simp) hq)

variable [Fintype V]

lemma stamp_congr (M : V → A) {x : V} (h : ∀ y, y-x ∈ G → P y = Q y) :
    law G (stamped M P) x = law G (stamped M Q) x := by
  ext a
  exact av_congr x (fun y hy => by rw [stamped,stamped,ind,ind,h y hy])

lemma stamp_zero (M : V → A) {x : V} (h : ∀ y, y-x ∈ G → ¬ Q y) :
    law G (stamped M Q) x = fun _ => 0 := by
  ext a
  have p : av G (stamped M Q a) x = av G (fun _ => 0) x :=
    av_congr x (fun y hy => by simp [stamped,ind,h y hy])
  exact p.trans (av_const G _ _)

variable [Fintype A] [Nontrivial A]

lemma Sliced.power (h : Sliced G P Q) (M : V → A) :
    powerOn G (signal M P) ≤ powerOn G (signal M Q) + width A * (visits P - visits Q) := by
  rw [power_law,power_law,←stamped_mean G M P,←stamped_mean G M Q,←mean_sub,
    ←mean_mul,←mean_add]
  apply mean_mono
  intro x
  rcases h x with a|b
  · rw [stamp_congr M a,sub_self,mul_zero,add_zero]
  · rw [stamp_zero M b,show mass (fun _ : A => (0:ℝ)) = 0 by simp [mass],sub_zero]
    exact le_add_of_nonneg_of_le (bSq_nonneg _)
      (bSq_bound (law_nonneg _ (stamped_nonneg _ _) _) (mass_stamp_le _ _ _ _))

lemma Sliced.sharp (h : Sliced G P Q) (M : V → A) :
    2 * powerOn G (signal M P) ≤
      2 * width A * (visits P - visits Q) + 3 * width A * loss G M Q := by
  linarith only [h.power M,strong_power G M Q]

end ExactStorage
end
