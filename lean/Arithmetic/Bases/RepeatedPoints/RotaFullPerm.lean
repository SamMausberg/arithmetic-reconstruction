import Arithmetic.Bases.RepeatedPoints.RotaFullSample
import Mathlib.Data.Fintype.Perm

/-!
# Sampling a fixed number of positions

The indicators of membership in a uniformly permuted sample satisfy an
upper bound for all joint moments. We deduce the bound by averaging the
last index of a joint membership event over all positions. Positions already
in the event can only increase the probability. Expanding a product gives an
exponential-moment comparison with independent Bernoulli variables.
-/

noncomputable section
open scoped Classical
open Finset Equiv Rota.Girth
namespace Rota.Full

variable {α : Type*} [Fintype α]

lemma sum_bit_set (S : Set α) : (∑ i, bit (i ∈ S)) = (S.ncard:ℝ) := by
  have he : univ.filter (fun i ↦ i ∈ S) = S.toFinset := by ext; simp
  simp only [bit, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card']

lemma sum_bit_perm (S : Set α) (σ : Perm α) :
    (∑ i, bit (σ i ∈ S)) = (S.ncard:ℝ) := by
  exact (Equiv.sum_comp σ (fun i ↦ bit (i ∈ S))).trans (sum_bit_set S)

omit [Fintype α] in
lemma card_set_perm (S : Set α) (σ : Perm α) :
    {i | σ i ∈ S}.ncard = S.ncard := by
  apply Set.ncard_congr (fun a _ ↦ σ a)
  · exact fun _ h ↦ h
  · exact fun _ _ _ _ h ↦ σ.injective h
  · exact fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩

namespace Permute

def hit (S : Set α) (I : Finset α) (σ : Perm α) : Prop := ∀ i ∈ I, σ i ∈ S

def law (α : Type*) [Fintype α] := Law.uniform (Perm α)

def switch (i j : α) : Perm (Perm α) where
  toFun σ := (Equiv.swap i j).trans σ
  invFun σ := (Equiv.swap i j).trans σ
  left_inv σ := by ext x; simp [Equiv.swap_apply_self]
  right_inv σ := by ext x; simp [Equiv.swap_apply_self]

lemma hit_perm (S : Set α) (I : Finset α) {i : α} (hi : i ∉ I) (j : α) :
    (law α).prob (hit S (insert i I)) ≤ (law α).prob (hit S (insert j I)) := by
  by_cases hj : j ∈ I
  · rw [Finset.insert_eq_of_mem hj]
    exact (law α).prob_mono fun σ h x hx ↦ h x (mem_insert_of_mem hx)
  · have he (σ : Perm α) : hit S (insert i I) (switch i j σ) ↔ hit S (insert j I) σ := by
      have hs (x : α) (hx : x ∈ I) : switch i j σ x = σ x := by
        change σ (Equiv.swap i j x) = _
        rw [Equiv.swap_apply_of_ne_of_ne (a:=i) (b:=j) (x:=x) (fun h ↦ hi (h ▸ hx)) (fun h ↦ hj (h ▸ hx))]
      have he' : switch i j σ i = σ j := by
        change σ (Equiv.swap i j i) = _
        rw [Equiv.swap_apply_left]
      simp only [hit, forall_mem_insert, he']
      exact and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦
        by rw [hs x hx]
    unfold law Law.prob Law.avg
    rw [← Equiv.sum_comp (switch i j) (fun σ ↦
      (Law.uniform (Perm α)).mass σ * bit (hit S (insert i I) σ))]
    simp only [Law.uniform, he, le_refl]

lemma hit_sum (S : Set α) (I : Finset α) :
    (∑ i, (law α).prob (hit S (insert i I))) = (law α).prob (hit S I) * S.ncard := by
  unfold Law.prob
  rw [← Law.avg_sum _ _ (fun i σ ↦ bit (hit S (insert i I) σ)), ← Law.avg_mul_const]
  apply Law.avg_congr
  intro σ
  by_cases h : hit S I σ
  · have he (i : α) : hit S (insert i I) σ ↔ σ i ∈ S := by
      rw [hit, forall_mem_insert]
      exact ⟨And.left, fun hi ↦ ⟨hi,h⟩⟩
    simp only [he, bit_of_true h, one_mul, sum_bit_perm]
  · have he (i : α) : ¬ hit S (insert i I) σ :=
      fun ha ↦ h fun x hx ↦ ha x (mem_insert_of_mem hx)
    simp only [bit_of_false h, bit_of_false (he _), sum_const_zero, zero_mul]

variable [Nonempty α]

def density (S : Set α) : ℝ := (S.ncard:ℝ) / Fintype.card α

lemma density_mul (S : Set α) : density S * Fintype.card α = S.ncard :=
  div_mul_cancel₀ _ (by positivity)

lemma density_nonneg (S : Set α) : 0 ≤ density S := by unfold density; positivity

lemma hit_prob (S : Set α) (I : Finset α) :
    (law α).prob (hit S I) ≤ (density S)^I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Law.prob, hit, notMem_empty, IsEmpty.forall_iff, implies_true, bit_of_true,
      Law.avg_const, card_empty, pow_zero, le_refl]
  | @insert i I hi ih =>
    have h := sum_le_sum (s := univ) (f := fun _ : α ↦ (law α).prob (hit S (insert i I)))
      (g := fun j ↦ (law α).prob (hit S (insert j I))) (fun j _ ↦ hit_perm S I hi j)
    rw [sum_const, card_univ, nsmul_eq_mul, hit_sum] at h
    rw [card_insert_of_notMem hi, pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (density_nonneg S))
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card α)
    rw [mul_assoc, density_mul, mul_comm _ (Fintype.card α : ℝ)]
    exact h

omit [Fintype α] [Nonempty α] in
lemma prod_bit_hit (S : Set α) (I : Finset α) (σ : Perm α) :
    (∏ i ∈ I, bit (σ i ∈ S)) = bit (hit S I σ) := by
  by_cases h : hit S I σ
  · rw [bit_of_true h]
    exact prod_eq_one fun i hi ↦ bit_of_true (h i hi)
  · rw [bit_of_false h]
    unfold hit at h
    push_neg at h
    obtain ⟨i,hi,hσ⟩ := h
    exact prod_eq_zero hi (bit_of_false hσ)

lemma product_bound (S : Set α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (law α).avg (fun σ ↦ ∏ i, (1 + bit (σ i ∈ S) * f i)) ≤
      ∏ i, (1 + density S * f i) := by
  simp only [Finset.prod_one_add]
  rw [Law.avg_sum (law α) univ.powerset (fun I σ ↦ ∏ i ∈ I, bit (σ i ∈ S) * f i)]
  apply sum_le_sum
  intro I _
  simp only [prod_mul_distrib, prod_bit_hit, Law.avg_mul_const, prod_const]
  exact mul_le_mul_of_nonneg_right (hit_prob S I) (prod_nonneg fun i _ ↦ hf i)

def deviation (S : Set α) (f : α → ℝ) (σ : Perm α) : ℝ :=
  (∑ i, bit (σ i ∈ S) * f i) - density S * ∑ i, f i

lemma deviation_le (S : Set α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (σ : Perm α) : deviation S f σ ≤ S.ncard := by
  unfold deviation
  refine le_trans (sub_le_self _ (mul_nonneg (density_nonneg _)
    (sum_nonneg fun i _ ↦ (hf i).1))) ?_
  calc
    _ ≤ ∑ i, bit (σ i ∈ S) := sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (bit_nonneg _) (hf i).2
    _ = _ := sum_bit_perm S σ

lemma deviation_compl (S : Set α) (f : α → ℝ) (σ : Perm α) :
    deviation S (fun i ↦ 1 - f i) σ = -deviation S f σ := by
  unfold deviation
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_bit_perm, density_mul]
  ring

omit [Nonempty α] in
lemma exp_prod (S : Set α) (f : α → ℝ) (t : ℝ) (σ : Perm α) :
    Real.exp (t * deviation S f σ) =
      (∏ i, (1 + bit (σ i ∈ S)*(Real.exp (t*f i) - 1))) *
        Real.exp (-(t * (density S * ∑ i, f i))) := by
  unfold deviation
  rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_sum, Real.exp_sum]
  congr 1
  exact prod_congr rfl fun i _ ↦ by
    by_cases h : σ i ∈ S <;> simp [h]

lemma perm_exp_bound (S : Set α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (law α).avg (fun σ ↦ Real.exp (t * deviation S f σ)) ≤ Real.exp (S.ncard * t ^ 2) := by
  have hg (i : α) : 0 ≤ Real.exp (t*f i) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf i).1))
  have hd := density_nonneg S
  have hb (i : α) : 1 + density S * (Real.exp (t*f i) - 1) ≤
      Real.exp (density S * (t*f i + t^2)) := by
    have hx := exp_linear_bound (show |f i| ≤ 1 by rw [abs_of_nonneg (hf i).1]; exact (hf i).2)
      (show |t| ≤ 1 by rwa [abs_of_nonneg ht])
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hx]) hd) le_rfl
  simp only [exp_prod]
  rw [Law.avg_mul_const]
  refine le_trans (mul_le_mul_of_nonneg_right
    (product_bound S (fun i ↦ Real.exp (t*f i) - 1) hg) (Real.exp_pos _).le) ?_
  calc
    _ ≤ (∏ i, Real.exp (density S * (t*f i + t^2))) *
        Real.exp (-(t * (density S * ∑ i, f i))) := by
      exact mul_le_mul_of_nonneg_right (prod_le_prod
        (fun i _ ↦ add_nonneg zero_le_one (mul_nonneg hd (hg i))) (fun i _ ↦ hb i))
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum, sum_add_distrib, ← mul_sum,
        sum_const, card_univ, nsmul_eq_mul, mul_add, ← mul_assoc (density S) _ (t ^ 2),
        density_mul]
      congr 1
      ring

lemma perm_tail (S : Set α) (f : α → ℝ) (ε : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (he : 0 < ε) :
    (law α).prob (fun σ ↦ ε < |deviation S f σ|) ≤
      2 * Real.exp (-ε ^ 2 / (8 * (S.ncard + 1))) := by
  have h (g : α → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :=
    upper_tail (law α) (deviation S g) S.ncard ε he (deviation_le S g hg)
      (fun _ h0 h1 ↦ perm_exp_bound S g hg h0 h1)
  have hl := h (fun i ↦ 1 - f i) (fun i ↦ ⟨sub_nonneg.mpr (hf i).2,
    sub_le_self _ (hf i).1⟩)
  simp only [deviation_compl] at hl
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h f hf) hl)
  refine le_trans ?_ ((law α).prob_or_le _ _)
  exact (law α).prob_mono fun σ hσ ↦ lt_abs.mp hσ

end Permute

variable {E : Type*} [Fintype E]

/-- All tests may use the same uniformly random permutation. -/
theorem perm_sample_poly (T : E → Set α) (f : E → α → ℝ) (k n : ℕ)
    (hf : ∀ e i, 0 ≤ f e i ∧ f e i ≤ 1)
    (hk : 100 ≤ k) (hn : k^100 ≤ n) (hE : Fintype.card E ≤ n^10)
    (hα : Fintype.card α = n) :
    ∃ σ : Perm α, ∀ e,
      |(∑ i, bit (σ i ∈ T e) * f e i) - ((T e).ncard:ℝ)/n * ∑ i, f e i| ≤ (n:ℝ)/k^10 := by
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  haveI : Nonempty α := Fintype.card_pos_iff.mp (hα.symm ▸ hn0)
  have hT (e : E) : (T e).ncard ≤ n := by
    rw [← hα, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  let P := fun e (σ : Perm α) ↦ (n:ℝ)/k^10 < |Permute.deviation (T e) (f e) σ|
  have hb : (Permute.law α).prob (fun σ ↦ ∃ e, P e σ) < 1 := by
    refine lt_of_le_of_lt ((Permute.law α).prob_exists_le P) ?_
    refine lt_of_le_of_lt (sum_le_sum ?_) ((poly_sum _ hk hn hE hT).trans_lt
      (one_div_lt_of_large hk hn))
    exact fun e _ ↦ Permute.perm_tail (T e) (f e) _ (hf e) (by positivity)
  obtain ⟨σ,_,hσ⟩ := exists_of_prob_lt_one _ _ hb
  refine ⟨σ, fun e ↦ ?_⟩
  have h : ¬ P e σ := fun he ↦ hσ ⟨e,he⟩
  simpa only [P, Permute.deviation, Permute.density, hα] using le_of_not_gt h

end Rota.Full
