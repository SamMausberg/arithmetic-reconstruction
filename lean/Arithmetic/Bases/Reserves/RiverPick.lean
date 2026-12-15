import Arithmetic.Bases.Reserves.RiverLaw

/-! # Averaging a single request and families of disjoint requests -/
noncomputable section
open scoped Classical
namespace Rota.Girth.River
open Finset Tree

variable {β : Type*} [Fintype β] {n : ℕ}

private lemma bit_card (S : Set β) : ∑ x, bit (x ∈ S) = (S.ncard : ℝ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp [bit]

def sample (S : Set β) (hn : 0 < n) (hS : S.ncard = 27*n) : Law β where
  mass z := (27 * (n:ℝ))⁻¹ * bit (z ∈ S)
  nonneg z := mul_nonneg (by positivity) (bit_nonneg _)
  total := by
    rw [← mul_sum, bit_card, hS]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

lemma sample_le (S : Set β) (hn : 0 < n) (hS : S.ncard = 27*n) (f g : β → ℝ)
    (h : ∀ z ∈ S, f z ≤ g z) :
    27 * (n:ℝ) * (sample S hn hS).avg f ≤ ∑ z, if z ∈ S then g z else 0 := by
  rw [Law.avg, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  change (27 * (n:ℝ)) * ((27 * (n:ℝ))⁻¹ * bit (z ∈ S) * f z) ≤ _
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  by_cases hz : z ∈ S
  · simpa [hz] using h z hz
  · simp [hz]

variable {ι : Type*} [Fintype ι] {Flag : ι → Option ι → Prop}
    {L : ι → Option ι → Set (ι × ι)} {D : Forest ι}

lemma lists_sum (F : Lists n Flag L) (j : ι) (f : Option ι → ℝ) (g : ι × ι → ℝ)
    (hg : ∀ z, 0 ≤ g z) (h₀ : ∀ k, ¬ Flag j k → f k = 0)
    (h₁ : ∀ k, Flag j k → 27 * (n:ℝ) * f k ≤
      ∑ z, if z ∈ L j k then g z else 0) :
    27 * (n:ℝ) * (∑ k, f k) ≤ ∑ z, g z := by
  let R (k : Option ι) (z : ι × ι) := Flag j k ∧ z ∈ L j k
  let a (k : Option ι) (z : ι × ι) := if R k z then g z else 0
  have hs (k : Option ι) : 27 * (n:ℝ) * f k ≤ ∑ z, a k z := by
    by_cases hk : Flag j k
    · simpa [a,R,hk] using h₁ k hk
    · simp [a,R,hk,h₀ k hk]
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun k _ ↦ hs k).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  by_cases hz : ∃ k, R k z
  · obtain ⟨k,hk⟩ := hz
    rw [sum_eq_single k]
    · simp [a,hk]
    · intro l _ hlk
      have hl : ¬ R l z := fun h ↦
        Set.disjoint_left.mp (F.disjoint j l k h.1 hk.1 hlk) h.2 hk.2
      simp [a,hl]
    · simp
  · have hno := not_exists.mp hz
    simpa [a,hno] using hg z

lemma sample_all (S : Set β) (hn : 0 < n) (hS : S.ncard = 27*n) (f : β → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    27 * (n:ℝ) * (sample S hn hS).avg f ≤ ∑ z, f z := by
  apply (sample_le _ _ _ f f (fun _ _ ↦ le_rfl)).trans
  apply sum_le_sum
  intro z _
  split
  · exact le_rfl
  exact hf z

lemma Lists.aggregate (F : Lists n Flag L) (hn : 0 < n) (j : ι)
    (f : Option ι → ℝ) (g : ι × ι → ℝ) (hg : ∀ z, 0 ≤ g z)
    (h₀ : ∀ k, ¬ Flag j k → f k = 0)
    (h₁ : ∀ k (hk : Flag j k), f k ≤ (sample (L j k) hn (F.card j k hk)).avg g) :
    27 * (n:ℝ) * (∑ k, f k) ≤ ∑ z, g z := by
  apply lists_sum F j _ _ hg h₀
  intro k hk
  exact (mul_le_mul_of_nonneg_left (h₁ k hk) (by positivity)).trans
    (sample_le _ _ _ g g (fun _ _ ↦ le_rfl))

lemma sum_some_le (f : Option ι → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ i, f (some i)) ≤ ∑ k, f k := by
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (hf none)

lemma pair_sum (hι : Fintype.card ι = n) (f : ι → Option ι → ℝ)
    (hf : ∀ j k, 0 ≤ f j k) (j : ι) :
    (∑ z : ι × ι, (f j (some z.1) + f z.2 (some z.1))) ≤
      (n : ℝ) * (∑ k, f j k) + ∑ l, ∑ k, f l k := by
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply add_le_add
  · simp only [sum_const, card_univ, hι, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_some_le _ (hf j)) (by positivity)
  · rw [sum_comm]
    exact sum_le_sum fun i _ ↦ sum_some_le _ (hf i)

end Rota.Girth.River
