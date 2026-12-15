import Arithmetic.Bases.LabelledGirth.RotaGirthDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local obstruction: counting lemmas

All estimates concern finite sets of rows or ordered pairs of rows.
The common parameter `f` bounds the number of frozen positions in any column.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set

variable {ι : Type*} [Fintype ι]

lemma count_sum (s : Set ι) [DecidablePred (· ∈ s)] :
    s.ncard = ∑ i, if i ∈ s then 1 else 0 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]

lemma count_prod (r : ι → ι → Prop) :
    {x : ι × ι | r x.1 x.2}.ncard = ∑ i, {k | r i k}.ncard := by
  classical
  rw [count_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ ↦ (count_sum {k | r i k}).symm)

lemma cover (s t : Set ι) (h : ∀ i, i ∈ s ∨ i ∈ t) :
    Fintype.card ι ≤ s.ncard + t.ncard := by
  have he : (Set.univ : Set ι) ⊆ s ∪ t := fun i _ ↦ h i
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    (Set.ncard_le_ncard he).trans (Set.ncard_union_le s t)

/-- Double count a relation. On each row of `S`, at most `b` positions are exempt.
Each column has at most `c` incidences. -/
lemma grid (S : Set ι) (R : ι → Set ι) {b c : ℕ}
    (hrow : ∀ i ∈ S, Fintype.card ι ≤ b + (R i).ncard)
    (hcol : ∀ k, {i | k ∈ R i}.ncard ≤ c) :
    S.ncard * Fintype.card ι ≤ S.ncard * b + Fintype.card ι * c := by
  classical
  have hc : (∑ i, (R i).ncard) ≤ Fintype.card ι * c := by
    simp_rw [count_sum (R _)]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ ↦ by
        simpa only [count_sum {i | k ∈ R i}, mem_setOf_eq] using hcol k
      _ = _ := by simp
  have ho : ∑ i, (if i ∈ S then Fintype.card ι else 0) ≤
      ∑ i, ((if i ∈ S then b else 0) + (R i).ncard) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simpa [hi] using hrow i hi
    · simp [hi]
  rw [Finset.sum_add_distrib] at ho
  rw [← Finset.sum_filter, ← Finset.sum_filter] at ho
  have he : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    rw [Finset.card_filter, count_sum S]
  simpa only [Finset.sum_const, smul_eq_mul, he] using
    ho.trans (Nat.add_le_add_left hc _)

variable {n d a f q : ℕ}

/-- Shared numerical assumptions for the local swap bounds. -/
structure Size (n d a f : ℕ) : Prop where
  dpos : 0 < d
  large : 1000 ≤ a
  big : 100 * a * d ≤ n
  frozen : a * f ≤ 3 * n

lemma Size.nbig (h : Size n d a f) : 100000 * d ≤ n :=
  (Nat.mul_le_mul_right d (show 100000 ≤ 100 * a by have := h.large; omega)).trans h.big

lemma Size.npos (h : Size n d a f) : 0 < n := by
  have := h.dpos
  have := h.nbig
  omega

lemma Size.fsmall (h : Size n d a f) : 1000 * f ≤ 3 * n :=
  (Nat.mul_le_mul_right f h.large).trans h.frozen

/-- A triangle estimate and the first averaging estimate use the same arithmetic. -/
lemma Size.coarse (h : Size n d a f)
    (hq : q * n ≤ q * (4 * d + 3 * f) + n * (2 * d)) : q ≤ 3 * d := by
  have hsmall : 3 * (4 * d + 3 * f) ≤ n := by
    have := h.fsmall
    have := h.nbig
    omega
  apply Nat.le_of_mul_le_mul_right _ h.npos
  nlinarith only [hq, Nat.mul_le_mul_left q hsmall]

/-- A single unaffected donor suffices after the coarse estimate is available. -/
lemma Size.sharp (h : Size n d a f)
    (hq : q * n ≤ q * (4 * d + 2 * f) + n * d) :
    a * q ≤ (a + 20) * d := by
  have hc : q ≤ 3 * d := h.coarse (hq.trans (Nat.add_le_add
    (Nat.mul_le_mul_left q (by omega)) (Nat.mul_le_mul_left n (by omega))))
  have hsmall : a * (4 * d + 2 * f) * 3 ≤ 20 * n := by
    have hb := h.big
    have hf := h.frozen
    nlinarith only [hb, hf]
  apply Nat.le_of_mul_le_mul_right _ h.npos
  nlinarith only [Nat.mul_le_mul_left a hq, Nat.mul_le_mul_left d hsmall,
    Nat.mul_le_mul_left (a * (4 * d + 2 * f)) hc]

end Rota.Girth.Pivot
