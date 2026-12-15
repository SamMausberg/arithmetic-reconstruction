import Arithmetic.Readers.StorageSlices

/-!
Counting simultaneous visitors. The second-moment lower bound uses
that the number of visitors is an integer. A surviving single visitor
improves the bound by two units.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {V I : Type*} [Fintype I]

lemma mean_sq_lower [Fintype V] [Nonempty V] (f : V → ℝ) :
    mean f ^ 2 ≤ mean (fun x => f x ^ 2) := by
  have h : 0 ≤ mean (fun x => f x ^ 2 - 2 * mean f * f x + mean f ^ 2) :=
    mean_nonneg (fun x => by linarith only [sq_nonneg (f x - mean f)])
  rw [mean_add,mean_sub,mean_const,mean_mul] at h
  linarith only [h]

lemma integer_sq (n : ℕ) : 5*(n:ℝ) ≤ (n:ℝ)^2 + 6 := by
  rcases le_or_gt n 2 with h|h
  · have b : (n:ℝ) ≤ 2 := by exact_mod_cast h
    linarith only [mul_nonneg (show 0 ≤ 2-(n:ℝ) by linarith only [b])
      (show 0 ≤ 3-(n:ℝ) by linarith only [b])]
  · have b : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith only [b])
      (show 0 ≤ (n:ℝ)-3 by linarith only [b])]

lemma count_single {P : I → V → Prop} {x : V} {i : I} (p : P i x)
    (h : ∀ j, i ≠ j → ¬P j x) : countVisits P x = 1 := by
  rw [countVisits,Fintype.sum_eq_single i]
  · exact if_pos p
  · exact fun j n => if_neg (h j (Ne.symm n))

lemma count_bound {P Q : I → V → Prop} (sub : ∀ i x, Q i x → P i x)
    (alone : ∀ i j, i ≠ j → ∀ x, Q i x → ¬P j x) (x : V) :
    5 * countVisits P x + 2 * countVisits Q x ≤ countVisits P x ^ 2 + 6 := by
  by_cases h : ∃ i, Q i x
  · obtain ⟨i,p⟩ := h
    rw [count_single (sub i x p) (fun j n => alone i j n x p),
      count_single p (fun j n g => alone i j n x p (sub j x g))]
    norm_num
  · have h0 : countVisits Q x = 0 :=
      Finset.sum_eq_zero (fun j _ => if_neg (fun e => h ⟨j,e⟩))
    obtain ⟨n,k⟩ := countVisits_nat P x
    rw [h0,mul_zero,add_zero,k]
    exact integer_sq n

lemma count_mean [Fintype V] [Nonempty V] {P Q : I → V → Prop}
    (sub : ∀ i x, Q i x → P i x)
    (alone : ∀ i j, i ≠ j → ∀ x, Q i x → ¬P j x) :
    5 * (∑ i, visits (P i)) + 2 * (∑ i, visits (Q i)) ≤
      mean (fun x => countVisits P x ^ 2) + 6 := by
  have h := mean_mono (count_bound sub alone)
  rw [mean_add,mean_mul,mean_mul,mean_visits,mean_visits,mean_add,mean_const] at h
  exact h

lemma visit_numeric {a m w : ℝ} (hw : 0 < w) (a2 : a^2 ≤ m) (h : 2*w*m ≤ 4*w*a) :
    a ≤ 2 := by
  have p : m ≤ 2*a :=
    le_of_mul_le_mul_left (by linarith only [h]) (mul_pos (show (0:ℝ) < 2 by norm_num) hw)
  by_contra! e
  have q := mul_pos (show 0 < a by linarith only [e]) (sub_pos.mpr e)
  linarith only [q,a2,p]

lemma visit_sharp {a b m w u v : ℝ} (hw : 0 < w) (a2 : a ≤ 2)
    (count : 5*a+2*b ≤ m+6) (du : 0 ≤ u)
    (p : 2*w*m ≤ 2*w*a + 3*w*a*u + 2*w*(a-b) + 3*w*v) :
    (a-u)+(b-v)+v/2 ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right a2 du
  have q : 2*m ≤ 2*a + 3*a*u + 2*(a-b) + 3*v :=
    le_of_mul_le_mul_left (by linarith only [p]) hw
  linarith only [h,q,count]

end ExactStorage
end
