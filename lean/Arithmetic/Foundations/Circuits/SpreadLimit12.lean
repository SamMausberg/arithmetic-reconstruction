import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The weighted counting argument in the threshold theorem.
The sample weights w and the positive weights x can be arbitrary
nonnegative real numbers satisfying the two estimates in weighted_bound.
-/

namespace ShortRemainder

open Finset
open scoped Classical

variable {I : Type*} [DecidableEq I]

/-- The shortest remainder exceeds t. -/
def bad (F : Finset (Finset I)) (t : ℕ) (X W : Finset I) : Prop :=
  ∀ A ∈ F, A ⊆ W ∪ X → t < (A \ W).card

noncomputable def first (F : Finset (Finset I)) (T : Finset I) : Finset I :=
  if h : ∃ A ∈ F, A ⊆ T then Classical.choose h else ∅

theorem first_card (F : Finset (Finset I)) (T : Finset I) (k : ℕ)
    (hF : ∀ A ∈ F, A.card ≤ k) : (first F T).card ≤ k := by
  unfold first
  split
  · rename_i h
    exact hF _ (Classical.choose_spec h).1
  · simp

/-- T and a subset of the first member in T suffice to recover W.
The subset must occur inside the independently selected X. -/
theorem recover (F : Finset (Finset I)) {X W : Finset I} (t : ℕ)
    (hX : X ∈ F) (hbad : bad F t X W) :
    ∃ T, ∃ D ∈ (first F T).powerset, D ⊆ T ∧ t < D.card ∧ D ⊆ X ∧ W = T \ D := by
  let G := F.filter (fun A => A ⊆ W ∪ X)
  have hg : G.Nonempty := ⟨X, mem_filter.mpr ⟨hX, subset_union_right⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image G (fun B => (B \ W).card) hg
  obtain ⟨ha, hsub⟩ := mem_filter.mp hA
  let D := A \ W
  let T := W ∪ D
  have hdx : D ⊆ X := by
    intro i hi
    exact (mem_union.mp (hsub (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have ht : ∃ B ∈ F, B ⊆ T := by
    refine ⟨A, ha, ?_⟩
    intro i hi
    by_cases hiw : i ∈ W
    · exact mem_union.mpr (Or.inl hiw)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi, hiw⟩))
  have hf : first F T ∈ F ∧ first F T ⊆ T := by
    unfold first
    rw [dif_pos ht]
    exact Classical.choose_spec ht
  have hsmall : first F T \ W ⊆ D := by
    intro i hi
    exact (mem_union.mp (hf.2 (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have hfg : first F T ∈ G :=
    mem_filter.mpr ⟨hf.1, hf.2.trans (union_subset_union (Subset.refl _) hdx)⟩
  have he : first F T \ W = D := eq_of_subset_of_card_le hsmall (hmin _ hfg)
  have hinc : D ⊆ first F T := he ▸ sdiff_subset
  refine ⟨T, D, mem_powerset.mpr hinc, subset_union_right, hbad A ha hsub, hdx, ?_⟩
  ext i
  simp only [T, D, mem_sdiff, mem_union]
  tauto

variable [Fintype I]

private theorem point_count (F : Finset (Finset I)) (t : ℕ) (w x : Finset I → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hw : ∀ T, 0 ≤ w T)
    (ratio : ∀ T D, D ⊆ T → w (T \ D) ≤ w T * r ^ D.card)
    (X : Finset I) (hX : X ∈ F) (hx : 0 ≤ x X) :
    (∑ W, if bad F t X W then w W * x X else 0) ≤
    ∑ T, ∑ D ∈ (first F T).powerset,
      w T * r ^ D.card * (if t < D.card ∧ D ⊆ X then x X else 0) := by
  let v (W T D : Finset I) :=
    if W = T \ D then w T * r ^ D.card * (if t < D.card ∧ D ⊆ X then x X else 0) else 0
  have hv (W T D : Finset I) : 0 ≤ v W T D := by
    unfold v
    have hwt := hw T
    split_ifs <;> positivity
  calc
    _ ≤ ∑ W, ∑ T, ∑ D ∈ (first F T).powerset, v W T D := by
      apply sum_le_sum
      intro W _
      split
      · rename_i hb
        obtain ⟨T, D, hd, hdt, hlarge, hdx, he⟩ := recover F t hX hb
        refine le_trans ?_ (single_le_sum (fun T _ => sum_nonneg (fun D _ => hv W T D))
          (mem_univ T))
        refine le_trans ?_ (single_le_sum (fun D _ => hv W T D) hd)
        unfold v
        rw [if_pos he, if_pos ⟨hlarge, hdx⟩, he]
        exact mul_le_mul_of_nonneg_right (ratio T D hdt) hx
      · exact sum_nonneg (fun T _ => sum_nonneg (fun D _ => hv W T D))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      rw [sum_comm]
      simp [v]

/-- If every long set has total positive mass at most L, the cost of
long remainders is at most L times (1+r)^k. For product samples of
density q the deletion multiplier r=(1-q)/q gives exactly q^(-k). -/
theorem weighted_bound (F : Finset (Finset I)) (t k : ℕ) (w x : Finset I → ℝ)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hw : ∀ T, 0 ≤ w T) (hx : ∀ X ∈ F, 0 ≤ x X)
    (hF : ∀ A ∈ F, A.card ≤ k)
    (ratio : ∀ T D, D ⊆ T → w (T \ D) ≤ w T * r ^ D.card)
    (spread : ∀ D : Finset I, t < D.card → (∑ X ∈ F, if D ⊆ X then x X else 0) ≤ L) :
    (∑ X ∈ F, ∑ W, if bad F t X W then w W * x X else 0) ≤
      (∑ T, w T) * L * (r + 1) ^ k := by
  refine le_trans (sum_le_sum (fun X hX => point_count F t w x r hr hw ratio X hX (hx X hX))) ?_
  rw [sum_comm, sum_mul, sum_mul]
  apply sum_le_sum
  intro T _
  rw [sum_comm]
  calc
    _ ≤ ∑ D ∈ (first F T).powerset, w T * L * r ^ D.card := by
      apply sum_le_sum
      intro D _
      rw [← mul_sum, mul_right_comm (w T) L (r ^ D.card)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw T) (pow_nonneg hr _))
      by_cases hd : t < D.card
      · simpa [hd] using spread D hd
      · simpa [hd] using hL
    _ = w T * L * (r + 1) ^ (first F T).card := by
      rw [← mul_sum]
      congr 1
      simpa using sum_pow_mul_eq_add_pow r 1 (first F T)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_left hr) (first_card F T k hF)) (mul_nonneg (hw T) hL)


/-- Product probability of a given set of outcomes. -/
noncomputable def bernoulli (q : ℝ) (S : Finset I) : ℝ :=
  q ^ S.card * (1 - q) ^ (Fintype.card I - S.card)

/-- For a product sample of density q it suffices to bound the mass of
each t-set by L. No lower bound on the mass of an atom is used. -/
theorem product_bound (F : Finset (Finset I)) (t k : ℕ) (x : Finset I → ℝ)
    (q L : ℝ) (hq : 0 < q) (hu : q ≤ 1) (hL : 0 ≤ L)
    (hx : ∀ X ∈ F, 0 ≤ x X) (hF : ∀ A ∈ F, A.card ≤ k)
    (spread : ∀ A : Finset I, A.card = t → (∑ X ∈ F, if A ⊆ X then x X else 0) ≤ L) :
    (∑ X ∈ F, ∑ W, if bad F t X W then bernoulli q W * x X else 0) ≤ L / q ^ k := by
  have hn : 0 ≤ 1 - q := sub_nonneg.mpr hu
  have hw (T : Finset I) : 0 ≤ bernoulli q T := by unfold bernoulli; positivity
  have ratio (T D : Finset I) (hd : D ⊆ T) :
      bernoulli q (T \ D) ≤ bernoulli q T * ((1 - q) / q) ^ D.card := by
    have hc := card_sdiff_add_card_eq_card hd
    have hb : Fintype.card I - (T \ D).card = Fintype.card I - T.card + D.card := by
      have := card_le_univ T
      omega
    have hp : q ^ T.card = q ^ (T \ D).card * q ^ D.card := by rw [← pow_add, hc]
    unfold bernoulli
    rw [hp, hb, pow_add, div_pow]
    apply le_of_eq
    field_simp
  have long (D : Finset I) (hd : t < D.card) :
      (∑ X ∈ F, if D ⊆ X then x X else 0) ≤ L := by
    obtain ⟨A, hA, hc⟩ := exists_subset_card_eq hd.le
    refine le_trans ?_ (spread A hc)
    apply sum_le_sum
    intro X hX
    by_cases hs : D ⊆ X
    · simp [hs, hA.trans hs]
    · rw [if_neg hs]
      split
      · exact hx X hX
      · exact le_rfl
  have norm : ∑ T : Finset I, bernoulli q T = 1 := by
    unfold bernoulli
    rw [Fintype.sum_pow_mul_eq_add_pow, show q + (1 - q) = 1 by ring, one_pow]
  have mult : (1 - q) / q + 1 = 1 / q := by field_simp; ring
  have bound := weighted_bound F t k (bernoulli q) x ((1 - q) / q) L
    (div_nonneg hn hq.le) hL hw hx hF ratio long
  rw [norm, one_mul, mult, div_pow, one_pow, ← mul_div_assoc, mul_one] at bound
  exact bound


end ShortRemainder
