import Arithmetic.Readers.StorageEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
A sharp upper bound on binary entropy by the geometric mean of the
two masses. We prove the estimate by scaling the smaller mass to one.
-/
noncomputable section
open Real
namespace ExactStorage

private def psi (x : ℝ) := x * (log (1+x^2) - log (x^2))
private def phi (x : ℝ) :=
  (1+x^2)*log (1+x^2) - x^2 * log (x^2) - 2*x*log 2

private lemma psi_deriv {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt psi (log (1+x^2) - log (x^2) - 2/(1+x^2)) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have a : 0 < 1+x^2 := by positivity
  have d : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have e : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := d.const_add 1
  have u := (hasDerivAt_id' x).mul ((e.log a.ne').sub (d.log (by positivity)))
  convert u using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

private lemma psi_le {x : ℝ} (hx : 1 ≤ x) : psi x ≤ log 2 := by
  have hanti : AntitoneOn psi (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun y hy => (psi_deriv hy).continuousAt.continuousWithinAt
    · exact fun y hy => (psi_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro t ht
    have h : 1 ≤ t := interior_subset ht
    have h0 : 0 < t := zero_lt_one.trans_le h
    have a : 0 < 1+t^2 := by positivity
    have b : 0 < t^2 := by positivity
    rw [(psi_deriv h).deriv, ← log_div a.ne' b.ne', sub_nonpos]
    apply (log_le_sub_one_of_pos (div_pos a b)).trans
    field_simp
    nlinarith only [h]
  have p := hanti (Set.left_mem_Ici) hx hx
  rw [show psi 1 = log 2 by norm_num [psi]] at p
  exact p

private lemma phi_deriv {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt phi (2 * (psi x - log 2)) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have a : 0 < 1+x^2 := by positivity
  have d : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have e : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := d.const_add 1
  have u := ((e.mul (e.log a.ne')).sub (d.mul (d.log (by positivity)))).sub
    (((hasDerivAt_id' x).const_mul 2).mul_const (log 2))
  convert u using 1
  unfold psi
  field_simp
  ring

private lemma phi_le {x : ℝ} (hx : 1 ≤ x) : phi x ≤ 0 := by
  have hanti : AntitoneOn phi (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun y hy => (phi_deriv hy).continuousAt.continuousWithinAt
    · exact fun y hy => (phi_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro t ht
    have h : 1 ≤ t := interior_subset ht
    rw [(phi_deriv h).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (psi_le h))
  have p := hanti (Set.left_mem_Ici) hx hx
  rw [show phi 1 = 0 by norm_num [phi]] at p
  exact p

private lemma binary_ordered {s t : ℝ} (ht : 0 ≤ t) (h : t ≤ s) :
    (s+t)*log (s+t) - (s*log s + t*log t) ≤ 2 * √(s*t) * log 2 := by
  rcases ht.eq_or_lt with ht|ht
  · simp [←ht]
  have hs : 0 < s := ht.trans_le h
  let x := √(s/t)
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div ht).mpr h)
  have x2 : x^2 = s/t := sq_sqrt (by positivity)
  have h2 : x^2 > 0 := by rw [x2]; positivity
  have h3 : 0 < 1 + x^2 := by positivity
  have sx : t*x^2 = s := by rw [x2, mul_div_cancel₀ _ ht.ne']
  have sy : t*(1+x^2) = s+t := by rw [mul_add, mul_one, sx, add_comm]
  have hz : √(s*t) = x*t := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by dsimp [x]; positivity)).mpr
    rw [mul_pow, ←sx]
    ring
  have a : log s = log t + log (x^2) := by
    rw [←log_mul ht.ne' h2.ne', sx]
  have b : log (s+t) = log t + log (1+x^2) := by
    rw [←log_mul ht.ne' h3.ne', sy]
  have p := mul_nonpos_of_nonneg_of_nonpos ht.le (phi_le hx)
  rw [a,b,hz,←sx]
  unfold phi at p
  linarith only [p]

lemma binary_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s+t)*log (s+t) - (s*log s + t*log t) ≤ 2 * √(s*t) * log 2 := by
  rcases le_total t s with h|h
  · exact binary_ordered ht h
  · rw [add_comm s t, add_comm (s*log s), mul_comm s t]
    exact binary_ordered hs h

lemma two_letters {A : Type*} [Fintype A] (h : Fintype.card A = 2) :
    ∃ x y : A, x ≠ y ∧ ∀ f : A → ℝ, (∑ a, f a) = f x + f y := by
  let e := (Fintype.equivFinOfCardEq h).symm
  refine ⟨e 0, e 1, e.injective.ne (by decide), ?_⟩
  intro f
  rw [← e.sum_comp f, Fin.sum_univ_two]

lemma binary_ent {A : Type*} [Fintype A] {x y : A}
    (h : ∀ f : A → ℝ, (∑ a, f a) = f x + f y)
    {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) :
    ent s ≤ 2 * √(s x * s y) * log 2 := by
  rw [ent_expand, mass, h, h]
  exact binary_bound (hs x) (hs y)

end ExactStorage
end
