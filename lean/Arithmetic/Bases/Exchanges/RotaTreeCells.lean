import Arithmetic.Bases.Exchanges.RotaTreeJoin

/-!
# Summing disjoint cell lists

A uniform draw costs a factor of the list size. After summing over requests
in one source column, disjointness lets us charge each cell at most once.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Tree
open Finset

variable {β : Type*} [Fintype β] {n : ℕ}

private lemma bit_card (S : Set β) : ∑ x, bit (x ∈ S) = (S.ncard : ℝ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp [bit]

def pick (S : Set β) (hn : 0 < n) (hS : S.ncard = 1000*n) : Law β where
  mass z := (1000 * (n:ℝ))⁻¹ * bit (z ∈ S)
  nonneg z := mul_nonneg (by positivity) (bit_nonneg _)
  total := by
    rw [← mul_sum, bit_card, hS]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

lemma pick_le (S : Set β) (hn : 0 < n) (hS : S.ncard = 1000*n) (f g : β → ℝ)
    (h : ∀ z ∈ S, f z ≤ g z) :
    1000 * (n:ℝ) * (pick S hn hS).avg f ≤ ∑ z, if z ∈ S then g z else 0 := by
  rw [Law.avg, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  change (1000 * (n:ℝ)) * ((1000 * (n:ℝ))⁻¹ * bit (z ∈ S) * f z) ≤ _
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  by_cases hz : z ∈ S
  · simpa [hz] using h z hz
  · simp [hz]

variable {ι : Type*} [Fintype ι] {Flag : ι → Option ι → Prop}
    {L : ι → Option ι → Set (ι × ι)} {D : Forest ι}

/-- One update of all the footprint laws. -/
def update (F : Fan n Flag L) (hn : 0 < n) (h : Small D) : Forest ι :=
  fun j k ↦ if hk : Flag j k then
    bindLaw (pick (L j k) hn (F.card j k hk)) (join h j)
  else pointLaw ∅

lemma lists_sum (F : Fan n Flag L) (j : ι) (f : Option ι → ℝ) (g : ι × ι → ℝ)
    (hg : ∀ z, 0 ≤ g z) (h₀ : ∀ k, ¬ Flag j k → f k = 0)
    (h₁ : ∀ k, Flag j k → 1000 * (n:ℝ) * f k ≤
      ∑ z, if z ∈ L j k then g z else 0) :
    1000 * (n:ℝ) * (∑ k, f k) ≤ ∑ z, g z := by
  let R (k : Option ι) (z : ι × ι) := Flag j k ∧ z ∈ L j k
  let a (k : Option ι) (z : ι × ι) := if R k z then g z else 0
  have hs (k : Option ι) : 1000 * (n:ℝ) * f k ≤ ∑ z, a k z := by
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

lemma cost_update (F : Fan n Flag L) (hn : 0 < n) (h : Small D)
    (j : ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    1000 * (n:ℝ) * (∑ k, cost (update F hn h j k) w ^ 2) ≤
      ∑ z : ι × ι, 12 * (w z.2 ^ 2 + cost (D j (some z.1)) w ^ 2 +
        cost (D z.2 (some z.1)) w ^ 2) := by
  apply lists_sum F j _ _ (fun z ↦ by positivity)
  · intro k hk
    simp [update, hk, cost, expense]
  · intro k hk
    have he : cost (update F hn h j k) w =
        (pick (L j k) hn (F.card j k hk)).avg (fun z ↦ cost (join h j z) w) := by
      simp only [update, dif_pos hk, cost, bind_avg]
    rw [he]
    apply (mul_le_mul_of_nonneg_left (avg_sq_le _ _) (by positivity : (0:ℝ) ≤ 1000*n)).trans
    exact pick_le _ _ _ _ _ fun z _ ↦ join_square h j z hw

lemma error_update (F : Fan n Flag L) (hn : 0 < n) (h : Small D) (j : ι) :
    1000 * (n:ℝ) * (∑ k, error Flag L j k (update F hn h j k)) ≤
      ∑ z : ι × ι, 2 * (error Flag L j (some z.1) (D j (some z.1)) +
       error Flag L z.2 (some z.1) (D z.2 (some z.1))) := by
  apply lists_sum F j _ _
    (fun _ ↦ mul_nonneg (by norm_num) (add_nonneg (error_nonneg ..) (error_nonneg ..)))
  · intro k hk
    simp [update, hk, error, Valid, Plan.leaf hk]
  · intro k hk
    unfold update
    rw [dif_pos hk, error, bind_prob]
    exact pick_le _ _ _ _ _ fun _ hz ↦ join_error F h hk hz

end Rota.Girth.Tree
