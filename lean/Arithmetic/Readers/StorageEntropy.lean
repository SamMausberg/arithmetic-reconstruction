import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Entropy of finite nonnegative mass vectors, in nats. Masses do not have
to sum to one. This convention keeps conditioning on null events harmless.
-/
noncomputable section
open Real
namespace ExactStorage

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

def mass (s : A → ℝ) : ℝ := ∑ a, s a

def ent (s : A → ℝ) : ℝ :=
  ∑ a, s a * (log (mass s) - log (s a))

lemma mass_nonneg {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) : 0 ≤ mass s :=
  Finset.sum_nonneg fun a _ => hs a

lemma le_mass {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) (a : A) : s a ≤ mass s :=
  Finset.single_le_sum (f := s) (fun i _ => hs i) (Finset.mem_univ a)

lemma mass_zero_iff {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) :
    mass s = 0 ↔ ∀ a, s a = 0 := by
  constructor
  · intro h a
    exact le_antisymm ((le_mass hs a).trans h.le) (hs a)
  · intro h
    simp [mass,h]

lemma mass_mono {s t : A → ℝ} (h : ∀ a, s a ≤ t a) : mass s ≤ mass t :=
  Finset.sum_le_sum fun a _ => h a

lemma mass_mul (r : ℝ) (s : A → ℝ) : mass (fun a => r * s a) = r * mass s := by
  simp only [mass, Finset.mul_sum]

lemma mass_sum (f : I → A → ℝ) :
    mass (fun a => ∑ i, f i a) = ∑ i, mass (f i) :=
  Finset.sum_comm

lemma ent_expand (s : A → ℝ) :
    ent s = mass s * log (mass s) - ∑ a, s a * log (s a) := by
  simp only [ent, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rfl

@[simp] lemma ent_zero : ent (fun _ : A => 0) = 0 := by simp [ent]

lemma ent_nonneg {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) : 0 ≤ ent s := by
  unfold ent
  apply Finset.sum_nonneg
  intro i _
  rcases (hs i).eq_or_lt with hi|hi
  · rw [← hi, zero_mul]
  · exact mul_nonneg hi.le (sub_nonneg.mpr (log_le_log hi (le_mass hs i)))

lemma ent_single {s : A → ℝ} (a : A) (ha : ∀ b, b ≠ a → s b = 0) : ent s = 0 := by
  have h : mass s = s a := Fintype.sum_eq_single a ha
  rw [ent_expand, Fintype.sum_eq_single a, h, sub_self]
  intro b hb
  rw [ha b hb, zero_mul]

lemma ent_mul (r : ℝ) (s : A → ℝ) :
    ent (fun a => r * s a) = r * ent s := by
  have h (x : ℝ) : (r*x)*log (r*x) = r*(x*log x) + (r*x)*log r := by
    by_cases hr : r = 0
    · simp [hr]
    by_cases hx : x = 0
    · simp [hx]
    rw [log_mul hr hx]
    ring
  rw [ent_expand, ent_expand, mass_mul, h]
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold mass
  ring

/-- The unnormalized one-point inequality, including zero masses. -/
lemma log_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with h0|h0
  · simpa [← h0] using hy
  have h1 := h h0
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h1 h0)) h0.le
  rw [log_div h1.ne' h0.ne', mul_sub x (y/x), mul_div_cancel₀ _ h0.ne', mul_one] at b
  exact b

/-- A reference measure gives a coding upper bound on entropy. -/
lemma ent_gibbs {s t : A → ℝ} {r : ℝ}
    (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (supp : ∀ a, 0 < s a → 0 < t a) (bound : mass t ≤ r) :
    ent s ≤ ∑ a, s a * (log r - log (t a)) := by
  rcases (mass_nonneg hs).eq_or_lt with hm|hm
  · have h := (mass_zero_iff hs).mp hm.symm
    simp [ent, h]
  have hr : 0 < r := by
    by_contra! h
    have z := (mass_zero_iff ht).mp (le_antisymm (bound.trans h) (mass_nonneg ht))
    have hs0 (a) : s a = 0 := by
      by_contra hne
      have := supp a (lt_of_le_of_ne (hs a) (Ne.symm hne))
      rw [z a] at this
      exact lt_irrefl _ this
    exact hm.ne' ((mass_zero_iff hs).mpr hs0)
  let b := mass s / r
  have hb : 0 < b := div_pos hm hr
  have step (a : A) :
      s a * (log (mass s) - log (s a)) - s a * (log r - log (t a)) ≤ b*t a - s a := by
    rcases (hs a).eq_or_lt with z|z
    · simpa [← z] using mul_nonneg hb.le (ht a)
    have p := supp a z
    have hl : log b = log (mass s) - log r := log_div hm.ne' hr.ne'
    have v := log_step z.le (mul_pos hb p).le (fun _ => mul_pos hb p)
    rw [log_mul hb.ne' p.ne', hl] at v
    linarith only [v]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun a _ => step a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at tot
  have hsm : b * mass t ≤ mass s := by
    have h := mul_le_mul_of_nonneg_left bound hb.le
    unfold b at h ⊢
    rw [div_mul_cancel₀ _ hr.ne'] at h
    exact h
  change ent s - _ ≤ b * mass t - mass s at tot
  linarith only [hsm, tot]

lemma ent_gibbs_expand {s t : A → ℝ} {r : ℝ}
    (hs : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 ≤ t a)
    (supp : ∀ a, 0 < s a → 0 < t a) (bound : mass t ≤ r) :
    ent s ≤ mass s * log r - ∑ a, s a * log (t a) := by
  have h := ent_gibbs hs ht supp bound
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  exact h

lemma ent_le_card {s : A → ℝ} (hs : ∀ a, 0 ≤ s a) :
    ent s ≤ mass s * log (Fintype.card A) := by
  have h := ent_gibbs_expand hs (t := fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => zero_lt_one) (r := (Fintype.card A : ℝ)) (by simp [mass])
  simpa using h

/-- Forgetting the index cannot decrease total conditional entropy. -/
lemma ent_sum_le {f : I → A → ℝ} (hf : ∀ i a, 0 ≤ f i a) :
    (∑ i, ent (f i)) ≤ ent (fun a => ∑ i, f i a) := by
  let g := fun a => ∑ i, f i a
  have hg (a) : 0 ≤ g a := Finset.sum_nonneg fun i _ => hf i a
  have pos (i : I) (a : A) (h : 0 < f i a) : 0 < g a :=
    h.trans_le (le_mass (s := fun j => f j a) (fun j => hf j a) i)
  have v := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    ent_gibbs (hf i) hg (pos i) le_rfl
  rw [Finset.sum_comm] at v
  simp only [← Finset.sum_mul] at v
  exact v

lemma ent_chain (f : I → A → ℝ) :
    ent (fun j : I × A => f j.1 j.2) =
      ent (fun i => mass (f i)) + ∑ i, ent (f i) := by
  simp only [ent_expand, mass, Fintype.sum_prod_type, Finset.sum_sub_distrib]
  ring

lemma ent_swap (f : I → A → ℝ) :
    ent (fun j : I × A => f j.1 j.2) =
      ent (fun j : A × I => f j.2 j.1) := by
  simp only [ent_expand, mass, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i a => f i a * log (f i a))]

lemma ent_cond_chain (f : I → A → ℝ) :
    ent (fun i => mass (f i)) + ∑ i, ent (f i) =
      ent (fun a => ∑ i, f i a) + ∑ a, ent (fun i => f i a) := by
  rw [← ent_chain, ent_swap, ent_chain (fun a i => f i a)]
  rfl

lemma ent_subadditive {f : I → A → ℝ} (hf : ∀ i a, 0 ≤ f i a) :
    ent (fun j : I × A => f j.1 j.2) ≤
      ent (fun i => mass (f i)) + ent (fun a => ∑ i, f i a) := by
  rw [ent_chain]
  exact add_le_add le_rfl (ent_sum_le hf)

end ExactStorage
end
