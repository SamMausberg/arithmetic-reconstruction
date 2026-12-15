import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log

/-!
# Limited independence and robust sunflowers

A finite proof of the spread estimate and the robust sunflower
corollary from “How much independence does a sunflower need?”.

* `Spread16.BitLaw` specifies the k-bit law by test functions.
* `Spread16.transfer_bits` bounds its miss probability from an
  independent product lower-tail estimate at a smaller bias.
* `Spread16.weighted_product` proves that estimate by a finite
  recurrence. Every trial splits the product sample into two
  independent sets. Success reduces width, failure spends budget.
* `Spread16.sunflower_trade` proves the trade between spread and
  independence. `Spread16.sunflower_miss` specializes to the stated
  constants, including q = 1.
* `Spread16.robust_subfamily` maximizes a rescaled containment count
  before the sample law is chosen.

The substitution and basis lemmas at the beginning are auxiliary
calculations for the later sections of the paper. The circuit bounds
and the analysis of locally perturbed marginals are outside this file.
-/

namespace Spread16
open Finset

variable {I : Type*} [DecidableEq I]

section Substitution
variable {K : Type*} [CommRing K]

/-- A missing witness raises the degree without changing the value. -/
theorem substitute (L : I → K) (A M : Finset I) (h : Disjoint A M)
    (miss : ∃ i ∈ M, L i = -1) :
    (∏ i ∈ A, L i) =
      -∑ B ∈ M.powerset.erase ∅, ∏ i ∈ A ∪ B, L i := by
  have vanish : ∏ i ∈ M, (1 + L i) = 0 := by
    obtain ⟨i,hi,neg⟩ := miss
    exact prod_eq_zero hi (by simp [neg])
  have aux : (∑ B ∈ M.powerset, ∏ i ∈ A ∪ B, L i) = 0 := by
    calc
      _ = ∑ B ∈ M.powerset, (∏ i ∈ A, L i) * ∏ i ∈ B, L i := by
        refine sum_congr rfl ?_
        intro B hb
        exact prod_union (h.mono_right (mem_powerset.mp hb))
      _ = _ := by rw [← mul_sum, ← prod_one_add, vanish, mul_zero]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset M)), union_empty] at aux
  exact eq_neg_of_add_eq_zero_left aux

/-- A branch stops in the advertised degree interval as soon as it
crosses D. The strict increase bounds the number of substitutions. -/
theorem step_degree {A M B : Finset I} {D w : ℕ}
    (small : A.card < D) (width : M.card ≤ w) (h : Disjoint A M)
    (hb : B ∈ M.powerset.erase ∅) :
    A.card < (A ∪ B).card ∧ (A ∪ B).card ≤ D + w - 1 := by
  obtain ⟨hne, hb'⟩ := mem_erase.mp hb
  have sub := mem_powerset.mp hb'
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have le := card_le_card sub
  rw [card_union_of_disjoint (h.mono_right sub)]
  omega
end Substitution

section Energy
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Single-layer second-moment estimate. For a fixed support A,
the coefficient mass over supersets of U is at most M times r^|U|.
Replacing each exact intersection by its upper bound on all supersets
and summing charges at most 2^a. -/
theorem overlap (A : Finset I) (B : Finset (Finset I))
    (wt : Finset I → K) (kernel : Finset I → K) (M r e p : K)
    (b : ℕ) (hn : ∀ T ∈ B, 0 ≤ wt T)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hp : 0 ≤ p) (hm : 0 ≤ M)
    (mass : ∀ U ⊆ A, (∑ T ∈ B with U ⊆ T, wt T) ≤ M * r ^ U.card)
    (moment : ∀ T ∈ B, kernel T ≤
      e ^ (A.card + b - 2 * (A ∩ T).card) * p ^ (A ∩ T).card)
    (size : ∀ T ∈ B, T.card = b)
    (small : r * p ≤ e ^ 2) :
    (∑ T ∈ B, wt T * kernel T) ≤ 2 ^ A.card * (M * e ^ (A.card + b)) := by
  let val := fun U : Finset I => e ^ (A.card + b - 2 * U.card) * p ^ U.card
  calc
    _ ≤ ∑ T ∈ B, ∑ U ∈ A.powerset, if A ∩ T = U then wt T * val U else 0 := by
      refine sum_le_sum ?_
      intro T hT
      rw [sum_ite_eq _ _ (fun U => wt T * val U),
        if_pos (mem_powerset.mpr inter_subset_left)]
      exact mul_le_mul_of_nonneg_left (moment T hT) (hn T hT)
    _ ≤ ∑ _U ∈ A.powerset, M * e ^ (A.card + b) := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro U hU
      rw [← sum_filter, ← sum_mul]
      by_cases hb : U.card ≤ b
      · have sc : 2 * U.card ≤ A.card + b := by
          have := card_le_card (mem_powerset.mp hU)
          omega
        have bound : (∑ T ∈ B with A ∩ T = U, wt T) ≤ M * r ^ U.card := by
          refine le_trans ?_ (mass U (mem_powerset.mp hU))
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro T hT
            obtain ⟨ht, ht'⟩ := mem_filter.mp hT
            exact mem_filter.mpr ⟨ht, ht' ▸ inter_subset_right⟩
          · intro T hT _
            exact hn T (mem_filter.mp hT).1
        calc
          _ ≤ M * r ^ U.card * val U := mul_le_mul_of_nonneg_right bound
            (mul_nonneg (pow_nonneg he _) (pow_nonneg hp _))
          _ = (M * e ^ (A.card + b - 2 * U.card)) * (r * p) ^ U.card := by
            unfold val
            rw [mul_pow]
            ring
          _ ≤ (M * e ^ (A.card + b - 2 * U.card)) * (e ^ 2) ^ U.card := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm (pow_nonneg he _))
            exact pow_le_pow_left₀ (mul_nonneg hr hp) small _
          _ = _ := by rw [mul_assoc, ← pow_mul, ← pow_add, Nat.sub_add_cancel sc]
      · have z : (B.filter fun T => A ∩ T = U) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro T hT
          obtain ⟨ht, heq⟩ := mem_filter.mp hT
          exact hb (heq ▸ ((card_le_card inter_subset_right).trans (size T ht).le))
        rw [z, sum_empty, zero_mul]
        exact mul_nonneg hm (pow_nonneg he _)
    _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
end Energy

/-- A basis of the core indicators covers all the inputs covered by
any of the cores. The calculation is valid over the seed field. -/
theorem core_cover {X K : Type*} [Field K] {S : Set (X → K)}
    {f : X → K} (mem : f ∈ Submodule.span K S) {x : X} (nonzero : f x ≠ 0) :
    ∃ g ∈ S, g x ≠ 0 := by
  by_contra! vanish
  apply nonzero
  clear nonzero
  induction mem using Submodule.span_induction with
  | mem g hg => exact vanish g hg
  | zero => rfl
  | add g h _ _ hg hh => simp [hg, hh]
  | smul a g _ hg => simp [hg]

section Bias
variable {K : Type*} [CommRing K] {Ω : Type*}

/-- All low outside coefficients cancel upon changing the bias and
conditioning a witness to be present. The sample weights are supported
on missed inputs, so each sample has a vanishing witness factor. -/
theorem bias_cancel (A M : Finset I) (h : Disjoint A M)
    (samples : Finset Ω) (wt : Ω → K) (L : Ω → I → K)
    (c : Finset I → K) (ρ ap aq : K) (shift : ρ * ap = aq)
    (coeff : ∀ C ⊆ M, c (A ∪ C) =
      ∑ z ∈ samples, wt z * ∏ i ∈ A ∪ C, L z i)
    (miss : ∀ z ∈ samples, ∃ i ∈ M, 1 + aq * L z i = 0) :
    ∑ C ∈ M.powerset, ρ ^ (A ∪ C).card * ap ^ C.card * c (A ∪ C) = 0 := by
  calc
    _ = ∑ C ∈ M.powerset, ∑ z ∈ samples,
        (ρ ^ A.card * wt z * ∏ i ∈ A, L z i) * ∏ i ∈ C, (aq * L z i) := by
      refine sum_congr rfl ?_
      intro C hC
      have sub := mem_powerset.mp hC
      rw [coeff C sub, card_union_of_disjoint (h.mono_right sub), pow_add, mul_sum]
      refine sum_congr rfl ?_
      intro z _
      rw [prod_union (h.mono_right sub), prod_mul_distrib, prod_const, ← shift, mul_pow]
      ring
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero ?_
      intro z hz
      obtain ⟨i,hi,zero⟩ := miss z hz
      rw [← mul_sum, ← prod_one_add, prod_eq_zero hi zero, mul_zero]
end Bias

section Spread
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Averaging the conditional character cost over a spread family.
Here v = p⁻¹-1 and r = R⁻¹. -/
theorem spread_moment (A : Finset I) (F : Finset (Finset I))
    (μ : Finset I → K) (v r : K) (hv : 0 ≤ v)
    (mass : ∀ U ⊆ A, (∑ M ∈ F with U ⊆ M, μ M) ≤ r ^ U.card) :
    (∑ M ∈ F, μ M * (1 + v) ^ (A ∩ M).card) ≤ (1 + v * r) ^ A.card := by
  calc
    _ = ∑ M ∈ F, ∑ U ∈ A.powerset, if U ⊆ M then μ M * v ^ U.card else 0 := by
      refine sum_congr rfl ?_
      intro M _
      have same : (A.powerset.filter (fun U => U ⊆ M)) = (A ∩ M).powerset := by
        ext U
        simp [subset_inter_iff]
      rw [← sum_filter, same]
      have expand := prod_one_add (f := fun _ => v) (A ∩ M)
      simp only [prod_const] at expand
      rw [expand, mul_sum]
    _ ≤ ∑ U ∈ A.powerset, (v * r) ^ U.card := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro U hU
      rw [← sum_filter, ← sum_mul, mul_pow, mul_comm (v ^ U.card)]
      exact mul_le_mul_of_nonneg_right (mass U (mem_powerset.mp hU)) (pow_nonneg hv _)
    _ = _ := by
      have expand := prod_one_add (f := fun _ => v * r) A
      simp only [prod_const] at expand
      exact expand.symm
end Spread

section Posterior
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fix one realized trial V. Each planted E distributes at most μ E of
mass among proposals F with F ∖ V ⊆ E. The retained residual law obeys
the same codegree bounds without any renormalization. -/
theorem residual_spread (S : Finset (Finset I)) (A V : Finset I)
    (μ : Finset I → K) (out : Finset I → Finset I → K) (r : K)
    (spread : (∑ E ∈ S with A ⊆ E, μ E) ≤ r ^ A.card)
    (pos : ∀ E ∈ S, ∀ F ∈ S, 0 ≤ out E F)
    (mass : ∀ E ∈ S, (∑ F ∈ S, out E F) ≤ μ E)
    (support : ∀ E ∈ S, ∀ F ∈ S, ¬ F \ V ⊆ E → out E F = 0) :
    (∑ E ∈ S, ∑ F ∈ S with A ⊆ F \ V, out E F) ≤ r ^ A.card := by
  apply le_trans _ spread
  rw [sum_filter]
  refine sum_le_sum ?_
  intro E hE
  split
  · apply le_trans _ (mass E hE)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun F hF _ => pos E hE F hF
  · rename_i nope
    apply le_of_eq
    refine sum_eq_zero ?_
    intro F hF
    obtain ⟨inS,contains⟩ := mem_filter.mp hF
    exact support E hE F inS fun sub => nope (contains.trans sub)

/-- Contribution of one proposed witness F to the next normalized
weight. Use c = 1/p, d = p/b, r = 1/R and z = ν(F)/τ. -/
theorem deposit (S : Finset (Finset I)) (F V : Finset I) (s : ℕ)
    (μ cost : Finset I → K) (c d r z : K)
    (width : F.card ≤ s) (hc : 0 ≤ c) (hd : 1 ≤ d) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (rc : r * c ≤ 1)
    (spread : (∑ E ∈ S with F \ V ⊆ E, μ E) ≤ r ^ (F \ V).card)
    (bound : ∀ E ∈ S, F \ V ⊆ E → cost E ≤ z * (d * c) ^ F.card * μ E) :
    (∑ E ∈ S with F \ V ⊆ E, cost E) * c ^ (F \ V).card ≤
      z * d ^ s * c ^ F.card := by
  have d0 := zero_le_one.trans hd
  have z0 := mul_nonneg hz (pow_nonneg (mul_nonneg d0 hc) F.card)
  calc
    _ ≤ z * (d * c) ^ F.card * (∑ E ∈ S with F \ V ⊆ E, μ E) *
        c ^ (F \ V).card := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
      rw [mul_sum]
      refine sum_le_sum ?_
      intro E hE
      exact bound E (mem_filter.mp hE).1 (mem_filter.mp hE).2
    _ ≤ z * (d * c) ^ F.card * r ^ (F \ V).card * c ^ (F \ V).card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left spread z0) (pow_nonneg hc _)
    _ = z * (d * c) ^ F.card * (r * c) ^ (F \ V).card := by rw [mul_assoc, mul_pow r c]
    _ ≤ z * (d * c) ^ F.card :=
      mul_le_of_le_one_right z0 (pow_le_one₀ (mul_nonneg hr hc) rc)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd width) hz) (pow_nonneg hc _)
end Posterior

section Comparison
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω J : Type*}

/-- Bessel inequality over a finite weighted sample, with an orthonormal
family stated only on the index set used by the proof. -/
theorem bessel [DecidableEq J] (X : Finset Ω) (A : Finset J)
    (p f : Ω → K) (g : J → Ω → K) (c : J → K)
    (pos : ∀ x ∈ X, 0 ≤ p x)
    (orth : ∀ i ∈ A, ∀ j ∈ A, (∑ x ∈ X, p x * g i x * g j x) =
      if i = j then 1 else 0)
    (coeff : ∀ i ∈ A, c i = ∑ x ∈ X, p x * f x * g i x) :
    (∑ i ∈ A, c i ^ 2) ≤ ∑ x ∈ X, p x * f x ^ 2 := by
  let P := fun x => ∑ i ∈ A, c i * g i x
  have pairing (h : Ω → K) :
      (∑ x ∈ X, p x * h x * P x) = ∑ i ∈ A, c i * (∑ x ∈ X, p x * h x * g i x) := by
    unfold P
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro x _
    ring
  have pc : ∀ i ∈ A, c i = ∑ x ∈ X, p x * P x * g i x := by
    intro i hi
    calc
      c i = ∑ j ∈ A, c j * (if i = j then (1 : K) else 0) := by simp [hi]
      _ = ∑ j ∈ A, c j * (∑ x ∈ X, p x * g i x * g j x) := by
        refine sum_congr rfl ?_
        intro j hj
        rw [orth i hi j hj]
      _ = _ := by
        rw [← pairing]
        refine sum_congr rfl ?_
        intro x _
        ring
  have calcP (h : Ω → K) (hh : ∀ i ∈ A, c i = ∑ x ∈ X, p x * h x * g i x) :
      (∑ x ∈ X, p x * h x * P x) = ∑ i ∈ A, c i ^ 2 := by
    rw [pairing]
    refine sum_congr rfl ?_
    intro i hi
    rw [← hh i hi, sq]
  have nonneg : 0 ≤ ∑ x ∈ X,
      (p x * f x ^ 2 - 2 * (p x * f x * P x) + p x * P x * P x) := by
    refine sum_nonneg ?_
    intro x hx
    convert mul_nonneg (pos x hx) (sq_nonneg (f x - P x)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, calcP f coeff, calcP P pc] at nonneg
  linarith

/-- The comparison at equal error budgets. The hypotheses correspond
to small-weight probability ≤ e and weighted energy ≤ α a e.
The conclusion is α ≤ 4e, with no square roots required. -/
theorem mean_comparison (X : Finset Ω) (P W G : Ω → K) (a e α : K)
    (pos : ∀ x ∈ X, 0 ≤ P x) (weight : ∀ x ∈ X, 0 ≤ W x)
    (ha : 0 < a) (he : 0 < e) (mass : ∑ x ∈ X, P x = 1)
    (mean : ∑ x ∈ X, P x * G x = α)
    (energy : (∑ x ∈ X, P x * G x ^ 2) ≤ α)
    (weighted : (∑ x ∈ X, P x * W x * G x ^ 2) ≤ α * a * e)
    (rare : (∑ x ∈ X, if W x < a then P x else 0) ≤ e) :
    α ≤ 4 * e := by
  have ae := mul_pos ha he
  have pt : (∑ x ∈ X, 4 * (a*e) * (P x * G x)) ≤
      ∑ x ∈ X, ((a*e) * (P x * G x ^ 2) + P x * W x * G x ^ 2 +
        4 * (a*e) * (if W x < a then P x else 0) + 4 * a * e ^ 2 * P x) := by
    refine sum_le_sum ?_
    intro x hx
    have hp := pos x hx
    split
    · have h₁ := mul_nonneg (mul_nonneg ae.le hp) (sq_nonneg (G x - 2))
      have h₂ := mul_nonneg (mul_nonneg hp (weight x hx)) (sq_nonneg (G x))
      have h₃ := mul_nonneg (mul_nonneg ha.le hp) (sq_nonneg e)
      linarith
    · rename_i h
      have h₁ := mul_nonneg (mul_nonneg ha.le hp) (sq_nonneg (G x - 2*e))
      have h₂ := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr (le_of_not_gt h))) (sq_nonneg (G x))
      have h₃ := mul_nonneg (mul_nonneg ae.le hp) (sq_nonneg (G x))
      linarith
  simp only [sum_add_distrib, ← mul_sum, mass, mean] at pt
  apply le_of_mul_le_mul_left _ ae
  linarith [mul_le_mul_of_nonneg_left energy ae.le, mul_le_mul_of_nonneg_left rare ae.le]
end Comparison
end Spread16

namespace Spread16
open Finset

section Fourier
variable {I Ω J K : Type*} [DecidableEq I]
variable [Field K]

def chi (L : Ω → I → K) (A : Finset I) (x : Ω) := ∏ i ∈ A, L x i

def density (L : Ω → I → K) (a : K) (A : Finset I) (x : Ω) :=
  ∏ i ∈ A, (1 + a * L x i)

def levels (U : Finset I) (l : ℕ) := U.powerset.filter fun A => A.card ≤ l

def Ortho (X : Finset Ω) (p : Ω → K) (L : Ω → I → K)
    (A : Finset (Finset I)) : Prop :=
  ∀ B ∈ A, ∀ C ∈ A, (∑ x ∈ X, p x * chi L B x * chi L C x) =
    if B = C then 1 else 0

/-- Pythagoras for scalar combinations in a finite orthonormal family. -/
theorem square_energy [DecidableEq J] (X : Finset Ω) (A : Finset J)
    (p : Ω → K) (g : J → Ω → K) (c : J → K)
    (orth : ∀ i ∈ A, ∀ j ∈ A, (∑ x ∈ X, p x * g i x * g j x) =
      if i = j then 1 else 0) :
    (∑ x ∈ X, p x * (∑ i ∈ A, c i * g i x) ^ 2) = ∑ i ∈ A, c i ^ 2 := by
  calc
    _ = ∑ i ∈ A, c i * ∑ j ∈ A, c j * ∑ x ∈ X, p x * g i x * g j x := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm (s := X)]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      refine sum_congr rfl ?_
      intro x _
      ring
    _ = _ := by
      refine sum_congr rfl ?_
      intro i hi
      have aux : (∑ j ∈ A, c j * ∑ x ∈ X, p x * g i x * g j x) = c i := by
        refine trans (b := ∑ j ∈ A, c j * if i = j then (1:K) else 0) ?_ ?_
        · refine sum_congr rfl ?_
          intro j hj
          rw [orth i hi j hj]
        · simp [hi]
      rw [aux, sq]

/-- Conditioning all coordinates of M to one preserves orthogonality
on the remaining coordinates. The likelihood is a product of 1+aL. -/
theorem outside_orthogonal (X : Finset Ω) (p : Ω → K) (L : Ω → I → K)
    (a : K) (U M : Finset I) (sub : M ⊆ U)
    (orth : Ortho X p L U.powerset) :
    Ortho X (fun x => p x * density L a M x) L (U \ M).powerset := by
  intro B hB C hC
  have b0 := mem_powerset.mp hB
  have c0 := mem_powerset.mp hC
  have d : Disjoint B M := by
    exact disjoint_left.mpr fun _ hi => (mem_sdiff.mp (b0 hi)).2
  calc
    _ = ∑ D ∈ M.powerset, a ^ D.card * ∑ x ∈ X, p x * chi L (B ∪ D) x * chi L C x := by
      simp only [mul_sum]
      rw [sum_comm (s := M.powerset)]
      refine sum_congr rfl ?_
      intro x _
      unfold density
      rw [prod_one_add, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl ?_
      intro D hD
      unfold chi
      rw [prod_mul_distrib, prod_const, prod_union (d.mono_right (mem_powerset.mp hD))]
      ring
    _ = _ := by
      rw [sum_eq_single ∅]
      · rw [union_empty, orth B (mem_powerset.mpr (b0.trans sdiff_subset))
          C (mem_powerset.mpr (c0.trans sdiff_subset))]
        simp
      · intro D hD nz
        have hsub := mem_powerset.mp hD
        have neq : B ∪ D ≠ C := by
          intro h
          obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr nz
          have k : i ∈ B ∪ D := mem_union_right _ hi
          exact (mem_sdiff.mp (c0 (h ▸ k))).2 (hsub hi)
        rw [orth _ (mem_powerset.mpr (union_subset (b0.trans sdiff_subset) (hsub.trans sub)))
          C (mem_powerset.mpr (c0.trans sdiff_subset)), if_neg neq, mul_zero]
      · simp

/-- All low outside coordinates of a restriction are complete fibres. -/
theorem low_fiber (U M B : Finset I) (l : ℕ) (m : M ⊆ U)
    (b : B ⊆ U \ M) (small : B.card + M.card ≤ l) :
    ((levels U l).filter fun A => A \ M = B) =
      M.powerset.image (fun C => B ∪ C) := by
  have d : Disjoint B M := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (b hi)).2
  ext A
  constructor
  · intro h
    obtain ⟨_,eq⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨A ∩ M, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← eq, sdiff_union_inter]
  · intro h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    have c := mem_powerset.mp hC
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (b.trans sdiff_subset) (c.trans m)), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint (d.mono_right c)]
      exact le_trans (Nat.add_le_add_left (card_le_card c) _) small
    · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint d, sdiff_eq_empty_iff_subset.mpr c,
          union_empty]

/-- The inside part of A determines A, given its outside part. -/
theorem fiber_size (D : Finset (Finset I)) (M B : Finset I) :
    (D.filter fun A => A \ M = B).card ≤ 2 ^ M.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun A => A ∩ M) ?_ ?_
  · intro A _
    exact mem_powerset.mpr inter_subset_right
  · intro A hA C hC eq
    obtain ⟨_,ea⟩ := mem_filter.mp hA
    obtain ⟨_,ec⟩ := mem_filter.mp hC
    change A ∩ M = C ∩ M at eq
    calc
      A = A \ M ∪ A ∩ M := (sdiff_union_inter _ _).symm
      _ = C \ M ∪ C ∩ M := by rw [ea,ec,eq]
      _ = C := sdiff_union_inter _ _


/-- One coefficient after setting the coordinates of M to one. -/
def restricted (D : Finset (Finset I)) (ρ a : K) (c : Finset I → K) (M B : Finset I) :=
  ∑ A ∈ D with A \ M = B, ρ ^ A.card * a ^ (A ∩ M).card * c A

theorem restricted_vanish (X : Finset Ω) (wt : Ω → K) (L : Ω → I → K)
    (ρ a aq : K) (shift : ρ * a = aq)
    (U M B : Finset I) (l : ℕ) (m : M ⊆ U)
    (b : B ⊆ U \ M) (small : B.card + M.card ≤ l)
    (miss : ∀ x ∈ X, ∃ i ∈ M, 1 + aq * L x i = 0)
    (c : Finset I → K) (coeff : ∀ A ∈ levels U l,
       c A = ∑ x ∈ X, wt x * chi L A x) :
    restricted (levels U l) ρ a c M B = 0 := by
  have d : Disjoint B M := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (b hi)).2
  have parts : ∀ C ∈ M.powerset, (B ∪ C) ∩ M = C := by
    intro C hC
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp d,
        inter_eq_left.mpr (mem_powerset.mp hC), empty_union]
  have inj : Set.InjOn (fun C => B ∪ C) (↑M.powerset : Set (Finset I)) := by
    intro C hC E hE eq
    change B ∪ C = B ∪ E at eq
    rw [← parts C hC, eq, parts E hE]
  have hcoeff : ∀ C ⊆ M, c (B ∪ C) =
      ∑ x ∈ X, wt x * ∏ i ∈ B ∪ C, L x i := by
    intro C hC
    apply coeff
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (b.trans sdiff_subset) (hC.trans m)), ?_⟩
    rw [card_union_of_disjoint (d.mono_right hC)]
    exact le_trans (Nat.add_le_add_left (card_le_card hC) _) small
  unfold restricted
  rw [low_fiber U M B l m b small, sum_image inj]
  refine trans ?_ (bias_cancel B M d X wt L c ρ a aq shift hcoeff miss)
  refine sum_congr rfl ?_
  intro C hC
  rw [parts C hC]

theorem restrict_value (D : Finset (Finset I)) (ρ a : K) (c : Finset I → K)
    (U M : Finset I) (x : Ω) (L : Ω → I → K)
    (sub : ∀ A ∈ D, A ⊆ U)
    (fixed : ∀ i ∈ M, L x i = a) :
    (∑ A ∈ D, (ρ ^ A.card * c A) * chi L A x) =
      ∑ B ∈ (U \ M).powerset, restricted D ρ a c M B * chi L B x := by
  have maps : ∀ A ∈ D, A \ M ∈ (U \ M).powerset := by
    intro A hA
    exact mem_powerset.mpr (sdiff_subset_sdiff (sub A hA) Subset.rfl)
  unfold restricted
  simp only [sum_mul]
  rw [← sum_fiberwise_of_maps_to (g := fun A => A \ M) maps
    (fun A => ρ ^ A.card * c A * chi L A x)]
  refine sum_congr rfl ?_
  intro B _
  refine sum_congr rfl ?_
  intro A hA
  have eq := (mem_filter.mp hA).2
  have parts : chi L A x = chi L B x * a ^ (A ∩ M).card := by
    unfold chi
    have d : Disjoint (A \ M) (A ∩ M) := by
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
    have val : (∏ i ∈ A ∩ M, L x i) = a ^ (A ∩ M).card := by
      rw [← prod_const]
      exact prod_congr rfl (fun i hi => fixed i (mem_inter.mp hi).2)
    rw [← eq, ← val, ← prod_union d, sdiff_union_inter]
  rw [parts]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem restrict_energy (D : Finset (Finset I)) (ρ a : K) (c : Finset I → K)
    (U M : Finset I) (w h : ℕ) (width : M.card ≤ w)
    (maps : ∀ A ∈ D, A ⊆ U)
    (low : ∀ B ⊆ U \ M, B.card < h → restricted D ρ a c M B = 0) :
    (∑ B ∈ (U \ M).powerset, (restricted D ρ a c M B) ^ 2) ≤
      2 ^ w * ∑ A ∈ D with h ≤ A.card,
          (ρ ^ A.card * a ^ (A ∩ M).card * c A) ^ 2 := by
  let high := D.filter fun A => h ≤ A.card
  let d := fun A : Finset I => ρ ^ A.card * a ^ (A ∩ M).card * c A
  have good : ∀ A ∈ high, A \ M ∈ (U \ M).powerset := by
    intro A hA
    exact mem_powerset.mpr (sdiff_subset_sdiff (maps A (mem_filter.mp hA).1) Subset.rfl)
  rw [← sum_fiberwise_of_maps_to (g := fun A => A \ M) good (fun A => d A ^ 2), mul_sum]
  refine sum_le_sum ?_
  intro B hB
  by_cases small : B.card < h
  · rw [low B (mem_powerset.mp hB) small, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (sum_nonneg fun _ _ => sq_nonneg _)
  · have same : (D.filter fun A => A \ M = B) = high.filter fun A => A \ M = B := by
      ext A
      constructor
      · intro hA
        obtain ⟨inD,eq⟩ := mem_filter.mp hA
        have sz : B.card ≤ A.card := by rw [← eq]; exact card_le_card sdiff_subset
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨inD, le_trans (le_of_not_gt small) sz⟩, eq⟩
      · intro hA
        obtain ⟨inH,eq⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp inH).1, eq⟩
    unfold restricted
    rw [same]
    let R := high.filter fun A => A \ M = B
    have cs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:K)) d
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    refine le_trans cs (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    have bound : R.card ≤ 2 ^ w := le_trans (fiber_size high M B)
      (Nat.pow_le_pow_right (by decide) width)
    exact_mod_cast bound

/-- Average the squared coefficients of the surviving terms. -/
theorem average_energy (D F : Finset (Finset I)) (μ c : Finset I → K)
    (ρ a v r η : K) (h : ℕ)
    (spread : ∀ U, (∑ M ∈ F with U ⊆ M, μ M) ≤ r ^ U.card)
    (hv : 0 ≤ v) (a2 : a ^ 2 = 1 + v) (hr : 0 ≤ r)
    (budget : ρ ^ 2 * (1 + v * r) ≤ η) (small : η ≤ 1) :
    (∑ M ∈ F, μ M * ∑ A ∈ D with h ≤ A.card,
        (ρ ^ A.card * a ^ (A ∩ M).card * c A) ^ 2) ≤
      η ^ h * ∑ A ∈ D, c A ^ 2 := by
  have hh := mul_nonneg (sq_nonneg ρ) (add_nonneg zero_le_one (mul_nonneg hv hr))
  have η0 := le_trans hh budget
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun A : Finset I =>
    h ≤ A.card) D) (fun _ _ _ => mul_nonneg (pow_nonneg η0 h) (sq_nonneg _)))
  refine sum_le_sum ?_
  intro A hA
  calc
    _ = ((ρ ^ 2) ^ A.card * c A ^ 2) * ∑ M ∈ F, μ M * (1 + v) ^ (A ∩ M).card := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro M _
      rw [← a2, ← pow_mul, ← pow_mul, mul_comm 2 A.card, mul_comm 2 (A ∩ M).card,
        pow_mul, pow_mul]
      ring
    _ ≤ ((ρ ^ 2) ^ A.card * c A ^ 2) * (1 + v*r) ^ A.card := by
      exact mul_le_mul_of_nonneg_left (spread_moment A F μ v r hv (fun U _ => spread U))
        (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
    _ = (ρ ^ 2 * (1 + v*r)) ^ A.card * c A ^ 2 := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (pow_le_pow_left₀ hh budget _)
        (pow_le_pow_of_le_one η0 small (mem_filter.mp hA).2)

/-- The weighted second moment of the transferred polynomial. Orthogonality
under the product law is enough; all the conditioned statements above
are derived here. -/
theorem weighted_fourier {Ξ : Type*}
    (X : Finset Ω) (wt : Ω → K) (L : Ω → I → K)
    (Z : Finset Ξ) (p : Ξ → K) (G : Ξ → I → K)
    (U : Finset I) (F : Finset (Finset I)) (μ : Finset I → K)
    (ρ a aq v r η : K) (l w : ℕ)
    (wide : w ≤ l) (sub : ∀ M ∈ F, M ⊆ U) (width : ∀ M ∈ F, M.card ≤ w)
    (pos : ∀ M ∈ F, 0 ≤ μ M)
    (spread : ∀ S, (∑ M ∈ F with S ⊆ M, μ M) ≤ r ^ S.card)
    (miss : ∀ M ∈ F, ∀ x ∈ X, ∃ i ∈ M, 1 + aq * L x i = 0)
    (fixed : ∀ z ∈ Z, ∀ i ∈ U, 1 + a * G z i = 0 ∨ G z i = a)
    (orth : Ortho Z p G U.powerset)
    (shift : ρ * a = aq)
    (hv : 0 ≤ v) (a2 : a ^ 2 = 1 + v) (hr : 0 ≤ r)
    (budget : ρ ^ 2 * (1 + v * r) ≤ η) (small : η ≤ 1)
    (c : Finset I → K)
    (coeff : ∀ A ∈ levels U l, c A = ∑ x ∈ X, wt x * chi L A x) :
    (∑ z ∈ Z, p z * (∑ M ∈ F, μ M * density G a M z) *
      (∑ A ∈ levels U l, (ρ ^ A.card * c A) * chi G A z) ^ 2) ≤
      2 ^ w * (η ^ (l-w+1) * ∑ A ∈ levels U l, c A ^ 2) := by
  let D := levels U l
  let P := fun z => ∑ A ∈ D, (ρ ^ A.card * c A) * chi G A z
  have inU : ∀ A ∈ D, A ⊆ U := fun _ hA => mem_powerset.mp (mem_filter.mp hA).1
  have reindex : (∑ z ∈ Z, p z * (∑ M ∈ F, μ M * density G a M z) * P z ^ 2) =
      ∑ M ∈ F, μ M * ∑ z ∈ Z, p z * density G a M z * P z ^ 2 := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro M _
    refine sum_congr rfl ?_
    intro z _
    ring
  rw [reindex]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (average_energy D F μ c ρ a v r η (l-w+1) spread hv a2 hr budget small)
    (pow_nonneg (by norm_num) w))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro M hM
  have m := sub M hM
  have sz := width M hM
  have vanish : ∀ B ⊆ U \ M, B.card < l-w+1 → restricted D ρ a c M B = 0 := by
    intro B hB deg
    exact restricted_vanish X wt L ρ a aq shift U M B l m hB (by omega)
      (miss M hM) c coeff
  rw [mul_left_comm ((2:K)^w)]
  apply mul_le_mul_of_nonneg_left _ (pos M hM)
  let s := restricted D ρ a c M
  calc
    _ = ∑ z ∈ Z, p z * density G a M z *
        (∑ B ∈ (U \ M).powerset, s B * chi G B z) ^ 2 := by
      refine sum_congr rfl ?_
      intro z hz
      by_cases zero : density G a M z = 0
      · rw [zero, mul_zero, zero_mul, zero_mul]
      have g : ∀ i ∈ M, G z i = a := by
        intro i hi
        exact (fixed z hz i (m hi)).resolve_left fun bad => zero (prod_eq_zero hi bad)
      unfold P
      rw [restrict_value D ρ a c U M z G inU g]
    _ = ∑ B ∈ (U \ M).powerset, s B ^ 2 :=
      square_energy Z _ _ _ s (outside_orthogonal Z p G a U M m orth)
    _ ≤ _ := restrict_energy D ρ a c U M w (l-w+1) sz inU vanish

/-- Complete finite transfer in the equal-error form used by the
sunflower theorem. T is any subset of missed inputs. Its mass cannot
exceed four times the small-weight probability budget ε. -/
theorem finite_comparison {Ξ : Type*}
    (X T : Finset Ω) (q : Ω → K) (L : Ω → I → K)
    (Z : Finset Ξ) (p : Ξ → K) (G : Ξ → I → K)
    (U : Finset I) (F : Finset (Finset I)) (μ : Finset I → K)
    (ρ a aq v r η b ε : K) (l w : ℕ)
    (wide : w ≤ l) (sub : ∀ M ∈ F, M ⊆ U) (width : ∀ M ∈ F, M.card ≤ w)
    (pos : ∀ M ∈ F, 0 ≤ μ M)
    (spread : ∀ S, (∑ M ∈ F with S ⊆ M, μ M) ≤ r ^ S.card)
    (t : T ⊆ X)
    (miss : ∀ M ∈ F, ∀ x ∈ T, ∃ i ∈ M, 1 + aq * L x i = 0)
    (posX : ∀ x ∈ X, 0 ≤ q x)
    (orthoX : Ortho X q L (levels U l))
    (posZ : ∀ z ∈ Z, 0 ≤ p z)
    (fixed : ∀ z ∈ Z, ∀ i ∈ U, 1 + a * G z i = 0 ∨ G z i = a)
    (orthoZ : Ortho Z p G U.powerset)
    (shift : ρ * a = aq)
    (hv : 0 ≤ v) (a2 : a ^ 2 = 1 + v) (hr : 0 ≤ r)
    (budget : ρ ^ 2 * (1 + v * r) ≤ η) (small : η ≤ 1)
    (hb : 0 < b) (he : 0 < ε)
    (tail : 2 ^ w * η ^ (l-w+1) ≤ b * ε)
    (rare : (∑ z ∈ Z, if (∑ M ∈ F, μ M * density G a M z) < b then p z else 0) ≤ ε) :
    (∑ x ∈ T, q x) ≤ 4 * ε := by
  classical
  let D := levels U l
  let c := fun A => ∑ x ∈ T, q x * chi L A x
  let P := fun z => ∑ A ∈ D, (ρ ^ A.card * c A) * chi G A z
  let W := fun z => ∑ M ∈ F, μ M * density G a M z
  have dt : X.filter (fun x => x ∈ T) = T := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨t h,h⟩⟩
  have besselBound : (∑ A ∈ D, c A ^ 2) ≤ ∑ x ∈ T, q x := by
    let f := fun x => if x ∈ T then (1:K) else 0
    have coeff : ∀ A ∈ D, c A = ∑ x ∈ X, q x * f x * chi L A x := by
      intro A _
      unfold f c
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [← sum_filter, dt]
    refine le_trans (bessel X D q f (chi L) c posX orthoX coeff) ?_
    unfold f
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_one, mul_zero]
    rw [← sum_filter, dt]
  have none : (∅ : Finset I) ∈ U.powerset := mem_powerset.mpr (empty_subset U)
  have inD : (∅ : Finset I) ∈ D := mem_filter.mpr ⟨none,by simp⟩
  have hW : ∀ z ∈ Z, 0 ≤ W z := by
    intro z hz
    refine sum_nonneg ?_
    intro M hM
    refine mul_nonneg (pos M hM) (prod_nonneg ?_)
    intro i hi
    rcases fixed z hz i (sub M hM hi) with zero | equal
    · exact zero.ge
    · rw [equal]
      exact add_nonneg zero_le_one (mul_self_nonneg a)
  have hZ : (∑ z ∈ Z, p z) = 1 := by
    simpa [chi] using orthoZ ∅ none ∅ none
  have mean : (∑ z ∈ Z, p z * P z) = ∑ x ∈ T, q x := by
    calc
      _ = ∑ A ∈ D, (ρ ^ A.card * c A) * ∑ z ∈ Z, p z * chi G A z := by
        unfold P
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro A _
        refine sum_congr rfl ?_
        intro z _
        ring
      _ = _ := by
        rw [sum_eq_single_of_mem ∅ inD]
        · simp [chi, c, hZ]
        · intro A hA h
          have zero : (∑ z ∈ Z, p z * chi G A z) = 0 := by
            simpa [chi, h] using orthoZ A (mem_filter.mp hA).1 ∅ none
          rw [zero, mul_zero]
  have η0 := le_trans (mul_nonneg (sq_nonneg ρ)
    (add_nonneg zero_le_one (mul_nonneg hv hr))) budget
  have energy : (∑ z ∈ Z, p z * P z ^ 2) ≤ ∑ x ∈ T, q x := by
    have od : Ortho Z p G D :=
      fun A hA B hB => orthoZ A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
    refine le_trans (square_energy Z D p (chi G) (fun A => ρ ^ A.card * c A) od).le ?_
    apply le_trans _ besselBound
    refine sum_le_sum ?_
    intro A _
    have bound : ρ ^ 2 ≤ 1 := by
      exact le_trans (le_mul_of_one_le_right (sq_nonneg ρ)
        (le_add_of_nonneg_right (mul_nonneg hv hr))) (budget.trans small)
    rw [mul_pow, ← pow_mul, mul_comm A.card 2, pow_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) bound)
  have weighted : (∑ z ∈ Z, p z * W z * P z ^ 2) ≤ (∑ x ∈ T, q x) * b * ε := by
    refine le_trans (weighted_fourier T q L Z p G U F μ ρ a aq v r η l w wide sub width
      pos spread miss fixed orthoZ shift hv a2 hr budget small c (fun _ _ => rfl)) ?_
    rw [← mul_assoc]
    have right := le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) besselBound
    apply le_trans (mul_le_mul tail besselBound
      (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hb.le he.le))
    exact le_of_eq (by ring)
  exact mean_comparison Z p W P b ε _ posZ hW hb he hZ mean energy weighted rare

end Fourier
end Spread16

namespace Spread16
open Finset

noncomputable section Bits
variable {I Ω : Type*} [DecidableEq I]

/-- Factorization on sets of at most k bits, in test-function form. -/
def BitLaw (X : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool) (U : Finset I)
    (q : ℝ) (k : ℕ) : Prop :=
  ∀ S ⊆ U, S.card ≤ k → ∀ f : I → Bool → ℝ,
    (∑ x ∈ X, μ x * ∏ i ∈ S, f i (Y x i)) =
    ∏ i ∈ S, (q * f i true + (1-q) * f i false)

def spin (a : ℝ) (b : Bool) := if b then a else -a⁻¹

def spins (a : ℝ) (Y : Ω → I → Bool) (x : Ω) (i : I) := spin a (Y x i)

def hitWeight (p : ℝ) (Z : Ω → I → Bool) (M : Finset I) (z : Ω) :=
  if ∀ i ∈ M, Z z i = true then (p⁻¹)^M.card else 0

theorem spin_zero {q a : ℝ} (ha : 0 < a) (hq : q * a ^ 2 = 1-q) :
    q * spin a true + (1-q) * spin a false = 0 := by
  simp only [spin, if_true, Bool.false_eq_true, if_false]
  field_simp
  linarith

theorem spin_unit {q a : ℝ} (ha : 0 < a) (hq : q * a ^ 2 = 1-q) :
    q * (spin a true * spin a true) + (1-q) * (spin a false * spin a false) = 1 := by
  simp only [spin, if_true, Bool.false_eq_true, if_false]
  have h : (1-q) * (-a⁻¹ * -a⁻¹) = q := by rw [← hq]; field_simp
  rw [h]
  linarith

omit [DecidableEq I] in
theorem spin_density (Z : Ω → I → Bool) (z : Ω) (M : Finset I) {a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (h : p * a ^ 2 = 1-p) :
    density (spins a Z) a M z = hitWeight p Z M z := by
  unfold hitWeight density
  split
  · rename_i yes
    rw [← prod_const]
    refine prod_congr rfl ?_
    intro i hi
    simp only [spins, spin, yes i hi, if_true]
    field_simp
    linarith
  · rename_i no
    push_neg at no
    obtain ⟨i,hi,neg⟩ := no
    refine prod_eq_zero hi ?_
    simp [spins, spin, neg, ha.ne']

theorem bit_pair (X : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool) (U : Finset I)
    (q a : ℝ) (k : ℕ)
    (ha : 0 < a) (hq : q * a ^ 2 = 1-q) (law : BitLaw X μ Y U q k)
    (A B : Finset I) (sub : A ∪ B ⊆ U) (degree : (A ∪ B).card ≤ k) :
    (∑ x ∈ X, μ x * chi (spins a Y) A x * chi (spins a Y) B x) =
      if A = B then 1 else 0 := by
  let f : I → Bool → ℝ := fun i b =>
    (if i ∈ A then spin a b else 1) * (if i ∈ B then spin a b else 1)
  have h (x : Ω) : (∏ i ∈ A ∪ B, f i (Y x i)) =
      chi (spins a Y) A x * chi (spins a Y) B x := by
    have eqA : ((A ∪ B).filter fun i => i ∈ A) = A := by ext; simp; exact Or.inl
    have eqB : ((A ∪ B).filter fun i => i ∈ B) = B := by ext; simp; exact Or.inr
    unfold f
    rw [prod_mul_distrib, ← prod_filter, ← prod_filter, eqA, eqB]
    rfl
  simp_rw [mul_assoc (μ _) (chi _ _ _), ← h]
  rw [law _ sub degree f]
  split
  · rename_i eq
    refine prod_eq_one ?_
    intro i hi
    rw [eq, union_idempotent] at hi
    simp only [f, eq, if_pos hi]
    exact spin_unit ha hq
  · rename_i neq
    have differing : ∃ i ∈ A ∪ B, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) := by
      by_contra! same
      apply neq
      ext i
      constructor
      · exact fun ia => (same i (mem_union_left _ ia)).1 ia
      · intro ib
        by_contra ia
        exact (same i (mem_union_right _ ib)).2 ia ib
    obtain ⟨i,hi,e⟩ := differing
    refine prod_eq_zero hi ?_
    rcases e with ⟨ia,ib⟩ | ⟨ia,ib⟩ <;>
      simpa [f, ia, ib] using spin_zero ha hq

theorem scalar_budget {a aq q p r : ℝ} {z : ℕ}
    (hp : 0 < p) (ha : 0 < a) (pdef : 2^(z+1)*p = q)
    (ap : p*a^2 = 1-p) (aqdef : q*aq^2 = 1-q) (rbound : r ≤ p)
    (vpos : 0 ≤ a ^ 2 - 1) :
    (aq / a)^2 * (1 + (a^2-1)*r) ≤ (1/2)^z := by
  have up : (1:ℝ) ≤ 2^(z+1) := one_le_pow₀ (by norm_num)
  have ple : p ≤ q := pdef ▸ le_mul_of_one_le_left hp.le up
  have small : (aq/a)^2 ≤ (1/2)^(z+1) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos ha), div_pow,one_pow,one_div,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = q*aq^2 := by rw [← pdef]; ring
      _ ≤ _ := by linarith
  have fee : 1 + (a^2-1)*r ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left rbound vpos]
  calc
    _ ≤ (aq/a)^2 * 2 := mul_le_mul_of_nonneg_left fee (sq_nonneg _)
    _ ≤ (1/2)^(z+1) * 2 := by linarith
    _ = _ := by rw [pow_succ]; ring

theorem numerical_tail {w D l z : ℕ}
    (cost : 25*w+26*(D+1) ≤ z*(l-w+1)) :
    (2:ℝ)^w * ((1/2)^z)^(l-w+1) ≤
      (1/2)^(24*(w+D+1)) * (1/4)^(D+1) := by
  have ht : (1/4:ℝ) = (1/2)^2 := by norm_num
  rw [ht, ← pow_mul, ← pow_mul, ← pow_add]
  calc
    _ ≤ (2:ℝ)^w * (1/2)^(w + (24*(w+D+1)+2*(D+1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by
      rw [pow_add (1/2:ℝ) w, ← mul_assoc, ← mul_pow]
      norm_num

/-- The main finite sunflower inequality, conditional only on the
weighted product lower-tail estimate. The two sample spaces need not
coincide. The set T is any event on which every witness fails. -/
theorem transfer_bits {Ξ : Type*}
    (X T : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool)
    (V : Finset Ξ) (ν : Ξ → ℝ) (Z : Ξ → I → Bool)
    (U : Finset I) (F : Finset (Finset I)) (m : Finset I → ℝ)
    (q p r : ℝ) (w D l z : ℕ)
    (wide : w ≤ l) (cost : 25*w+26*(D+1) ≤ z*(l-w+1))
    (pdef : 2^(z+1)*p = q) (hp : 0 < p) (hq : q < 1) (hr : 0 ≤ r) (rb : r ≤ p)
    (sub : ∀ M ∈ F, M ⊆ U) (width : ∀ M ∈ F, M.card ≤ w)
    (pos : ∀ M ∈ F, 0 ≤ m M)
    (spread : ∀ S, (∑ M ∈ F with S ⊆ M, m M) ≤ r ^ S.card)
    (t : T ⊆ X)
    (miss : ∀ M ∈ F, ∀ x ∈ T, ∃ i ∈ M, Y x i = false)
    (posX : ∀ x ∈ X, 0 ≤ μ x)
    (lawX : BitLaw X μ Y U q (2*l))
    (posZ : ∀ z ∈ V, 0 ≤ ν z)
    (lawZ : BitLaw V ν Z U p U.card)
    (rare : (∑ z ∈ V, if (∑ M ∈ F, m M * hitWeight p Z M z) <
      (1/2:ℝ)^(24*(w+D+1)) then ν z else 0) ≤ (1/4:ℝ)^(D+1)) :
    (∑ x ∈ T, μ x) ≤ (1/4:ℝ)^D := by
  let a := Real.sqrt ((1-p)/p)
  let aq := Real.sqrt ((1-q)/q)
  have twice : (2:ℝ) ≤ 2^(z+1) := by
    rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=z)]
  have small : 2*p ≤ q := pdef ▸ mul_le_mul_of_nonneg_right twice hp.le
  have p1 : p < 1 := by linarith
  have q0 : 0 < q := by linarith
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr p1) hp)
  have haq : 0 < aq := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hq) q0)
  have ap : p*a^2 = 1-p := by
    unfold a
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr p1.le) hp.le)]
    field_simp
  have aqdef : q*aq^2 = 1-q := by
    unfold aq
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq.le) q0.le)]
    field_simp
  have vpos : 0 ≤ a ^ 2 - 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have ox : Ortho X μ (spins aq Y) (levels U l) := by
    intro A hA B hB
    obtain ⟨aU,ad⟩ := mem_filter.mp hA
    obtain ⟨bU,bd⟩ := mem_filter.mp hB
    refine bit_pair X μ Y U q aq _ haq aqdef lawX A B
      (union_subset (mem_powerset.mp aU) (mem_powerset.mp bU)) ?_
    apply le_trans (card_union_le _ _)
    omega
  have oz : Ortho V ν (spins a Z) U.powerset := by
    intro A hA B hB
    have ss := union_subset (mem_powerset.mp hA) (mem_powerset.mp hB)
    exact bit_pair V ν Z U p a _ ha ap lawZ A B ss (card_le_card ss)
  have vanish : ∀ M ∈ F, ∀ x ∈ T, ∃ i ∈ M, 1 + aq * spins aq Y x i = 0 := by
    intro M hM x hx
    obtain ⟨i,hi,zero⟩ := miss M hM x hx
    exact ⟨i,hi,by simp [spins,spin,zero,haq.ne']⟩
  have fixed : ∀ z ∈ V, ∀ i ∈ U, 1 + a * spins a Z z i = 0 ∨ spins a Z z i = a := by
    intro z _ i _
    cases h : Z z i <;> simp [spins, spin, h, ha.ne']
  have shift : aq/a*a = aq := div_mul_cancel₀ _ ha.ne'
  have final := finite_comparison X T μ (spins aq Y) V ν (spins a Z) U F m
    (aq/a) a aq (a^2-1) r ((1/2)^z) ((1/2)^(24*(w+D+1))) ((1/4)^(D+1)) l w
    wide sub width pos spread t vanish posX ox posZ fixed oz shift vpos
    (by ring) hr (scalar_budget hp ha pdef ap aqdef rb vpos)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (by positivity) (by positivity) (numerical_tail cost)
  simp_rw [fun M z => spin_density Z z M ha hp ap] at final
  apply le_trans (final rare)
  rw [pow_succ]
  exact le_of_eq (by ring)

end Bits
end Spread16

namespace Spread16
open Finset
noncomputable section Product
variable {I : Type*} [DecidableEq I] [Fintype I]

def bit (V : Finset I) (i : I) : Bool := decide (i ∈ V)

def mass (p : ℝ) (V : Finset I) : ℝ := ∏ i : I, if i ∈ V then p else 1-p

def hit (p : ℝ) (E V : Finset I) : ℝ := if E ⊆ V then (p⁻¹)^E.card else 0

theorem mass_pos {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) (V : Finset I) :
    0 ≤ mass p V := by
  exact prod_nonneg fun _ _ => iteInduction (fun _ => hp) (fun _ => sub_nonneg.mpr h)

theorem tensor (p : ℝ) (f : I → Bool → ℝ) :
    (∑ V : Finset I, mass p V * ∏ i : I, f i (bit V i)) =
      ∏ i : I, (p * f i true + (1-p) * f i false) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl ?_
  intro V _
  unfold mass
  rw [← prod_mul_distrib, ← prod_mul_prod_compl V]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [bit,hi]
  · change _ = ∏ i ∈ Vᶜ, (1-p) * f i false
    exact prod_congr rfl fun i hi => by simp [bit,mem_compl.mp hi]

theorem independent_product (p : ℝ) :
    BitLaw univ (mass p) bit (univ : Finset I) p (univ : Finset I).card := by
  intro S hS _ f
  let g := fun i b => if i ∈ S then f i b else 1
  calc
    _ = ∑ V : Finset I, mass p V * ∏ i : I, g i (bit V i) := by
      refine sum_congr rfl ?_
      intro V _
      congr 1
      exact prod_subset_one_on_sdiff hS (fun i hi => by simp [g,(mem_sdiff.mp hi).2])
        (fun i hi => by simp [g,hi])
    _ = _ := by
      rw [tensor]
      refine (prod_subset_one_on_sdiff hS ?_ ?_).symm
      · intro i hi
        simp [g,(mem_sdiff.mp hi).2]
      · intro i hi
        simp [g,hi]

theorem mass_one (p : ℝ) : (∑ V : Finset I, mass p V) = 1 := by
  simpa using tensor p (fun (_:I) _ => (1:ℝ))

theorem prob_all (p : ℝ) (E : Finset I) :
    (∑ V : Finset I, mass p V * (if E ⊆ V then 1 else 0)) = p ^ E.card := by
  let f := fun (_ : I) b => if b = true then (1:ℝ) else 0
  have ind := independent_product p E (subset_univ E) (card_le_univ E) f
  have aux : ∀ V : Finset I, (∏ i ∈ E, f i (bit V i)) = if E ⊆ V then 1 else 0 := by
    intro V
    split
    · rename_i ss
      exact prod_eq_one fun i hi => by simp [f, bit, ss hi]
    · rename_i ns
      obtain ⟨i,hi,no⟩ := not_subset.mp ns
      exact prod_eq_zero hi (by simp [f,bit,no])
  simp_rw [aux] at ind
  simpa [f] using ind

def atom (T : Finset I) (i : I) (b : Bool) : ℝ := if bit T i = b then 1 else 0

theorem atom_expand (f : Finset I → ℝ) (V : Finset I) :
    f V = ∑ T : Finset I, f T * ∏ i : I, atom T i (bit V i) := by
  rw [sum_eq_single_of_mem V (mem_univ V)]
  · simp [atom]
  · intro T _ ne
    have ex : ∃ i, bit T i ≠ bit V i := by
      by_contra! all
      exact ne (Finset.ext fun i => by simpa [bit] using all i)
    obtain ⟨i,hi⟩ := ex
    rw [prod_eq_zero (mem_univ i) (by simp [atom,hi]), mul_zero]

omit [Fintype I] in
theorem bit_union (A B : Finset I) (i : I) :
    bit (A ∪ B) i = (bit A i || bit B i) := by simp [bit]

theorem force_factor (p : ℝ) (E V : Finset I) :
    hit p E V = ∏ i : I, if i ∈ E then (if bit V i then p⁻¹ else 0) else 1 := by
  rw [← prod_filter]
  have eq : (univ.filter fun i => i ∈ E) = E := by ext; simp
  rw [eq]
  unfold hit
  split
  · rename_i yes
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [bit,yes hi]
  · rename_i no
    obtain ⟨i,hi,bad⟩ := not_subset.mp no
    exact (prod_eq_zero hi (by simp [bit,bad])).symm

theorem planting_tensor (p : ℝ) (hp : 0 < p) (E : Finset I) (f : I → Bool → ℝ) :
    (∑ V : Finset I, mass p V * ∏ i : I, f i (bit (E ∪ V) i)) =
    ∑ V : Finset I, mass p V * hit p E V * ∏ i : I, f i (bit V i) := by
  let g := fun i b => f i (bit E i || b)
  let h := fun i (b : Bool) =>
    (if i ∈ E then (if b then p⁻¹ else 0) else 1) * f i b
  simp_rw [bit_union, force_factor, mul_assoc (mass _ _) _ (∏ i : I, _), ← prod_mul_distrib]
  rw [tensor p g, tensor p h]
  refine prod_congr rfl ?_
  intro i _
  by_cases hi : i ∈ E
  · simp [g,h,bit,hi,hp.ne']
    ring
  · simp [g,h,bit,hi]

theorem planting (p : ℝ) (hp : 0 < p) (E : Finset I) (f : Finset I → ℝ) :
    (∑ V : Finset I, mass p V * f (E ∪ V)) =
    ∑ V : Finset I, mass p V * hit p E V * f V := by
  let g := fun T => atom (I := I) T
  calc
    _ = ∑ T : Finset I, f T * ∑ V : Finset I, mass p V * ∏ i : I, g T i (bit (E ∪ V) i) := by
      conv_lhs => arg 2; ext V; rw [atom_expand f]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold g; ring
    _ = _ := by
      simp_rw [planting_tensor p hp E]
      conv_rhs => arg 2; ext V; rw [atom_expand f]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold g; ring

theorem union_tensor (b c p : ℝ) (eq : p = b + (1-b)*c) (f : I → Bool → ℝ) :
    (∑ V : Finset I, mass b V * ∑ E : Finset I, mass c E *
      ∏ i : I, f i (bit (V ∪ E) i)) =
    ∑ V : Finset I, mass p V * ∏ i : I, f i (bit V i) := by
  let h := fun i x => c * f i (x || true) + (1-c) * f i (x || false)
  simp_rw [bit_union]
  simp_rw [fun (V : Finset I) => tensor c (fun i x => f i (bit V i || x))]
  rw [tensor b h, tensor]
  refine prod_congr rfl ?_
  intro i _
  simp [h,eq]
  ring

/-- A fixed first trial and a fresh, independent trial give the exact
product law at the combined rate. This also permits induction with a
fresh remaining rate after each accepted or rejected trial. -/
theorem union_law (b c p : ℝ) (eq : p = b + (1-b)*c) (f : Finset I → ℝ) :
    (∑ V : Finset I, mass b V * ∑ E : Finset I, mass c E * f (V ∪ E)) =
    ∑ V : Finset I, mass p V * f V := by
  let g := fun T => atom (I := I) T
  calc
    _ = ∑ T : Finset I, f T * ∑ V : Finset I, mass b V *
        ∑ E : Finset I, mass c E * ∏ i : I, g T i (bit (V ∪ E) i) := by
      conv_lhs => arg 2; ext V; arg 2; arg 2; ext E; rw [atom_expand f]
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset (Finset I))) (t := univ)
        (f := fun T V => ∑ E : Finset I, f T * (mass b V *
        (mass c E * ∏ i : I, g T i (bit (V ∪ E) i))))]
      refine sum_congr rfl ?_
      intro V _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold g; ring
    _ = _ := by
      simp_rw [union_tensor b c p eq]
      conv_rhs => arg 2; ext V; rw [atom_expand f]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold g; ring
end Product
end Spread16

namespace Spread16
open Finset
noncomputable section Shrink
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The upper mass, support and spread conditions are inherited by
every retained residual distribution. -/
structure Good (μ : Finset I → ℝ) (s : ℕ) (r : ℝ) : Prop where
  pos : ∀ E, 0 ≤ μ E
  total : (∑ E, μ E) ≤ 1
  width : ∀ E, μ E ≠ 0 → E.card ≤ s
  codeg : ∀ U, (∑ E with U ⊆ E, μ E) ≤ r ^ U.card

def W (p : ℝ) (μ : Finset I → ℝ) (V : Finset I) :=
  ∑ E, μ E * hit p E V

def raw (b τ : ℝ) (μ : Finset I → ℝ) (V E F : Finset I) :=
  if W b μ (E ∪ V) < τ then 0 else μ E * (μ F * hit b F (E ∪ V)) / W b μ (E ∪ V)

def retain (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V E F : Finset I) :=
  if (F \ V).card ≤ s/2 then raw b τ μ V E F else 0

def nextLaw (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V G : Finset I) :=
  ∑ E, ∑ F with F \ V = G, retain s b τ μ V E F

variable {μ : Finset I → ℝ} {s : ℕ} {b τ r : ℝ}
omit [Fintype I] in
theorem hit_pos {p : ℝ} (hp : 0 ≤ p) (E V : Finset I) :
    0 ≤ hit p E V := by
  unfold hit
  split <;> positivity

theorem raw_pos (good : Good μ s r) (hb : 0 ≤ b) (ht : 0 < τ)
    (V E F : Finset I) : 0 ≤ raw b τ μ V E F := by
  unfold raw
  split
  · exact le_rfl
  · rename_i h
    exact div_nonneg (mul_nonneg (good.pos E) (mul_nonneg (good.pos F) (hit_pos hb _ _)))
      (le_trans ht.le (le_of_not_gt h))

theorem retain_pos (good : Good μ s r) (hb : 0 ≤ b) (ht : 0 < τ)
    (V E F : Finset I) : 0 ≤ retain s b τ μ V E F := by
  exact iteInduction (fun _ => raw_pos good hb ht _ _ _) (fun _ => le_rfl)

theorem raw_mass (μ : Finset I → ℝ) (b : ℝ) (ht : 0 < τ) (V E : Finset I) :
    (∑ F, raw b τ μ V E F) = if W b μ (E ∪ V) < τ then 0 else μ E := by
  unfold raw
  by_cases h : W b μ (E ∪ V) < τ
  · simp [h]
  · simp only [if_neg h]
    rw [← sum_div, ← mul_sum]
    exact mul_div_cancel_right₀ _ (ne_of_gt (lt_of_lt_of_le ht (le_of_not_gt h)))

theorem retain_mass (good : Good μ s r) (hb : 0 ≤ b) (ht : 0 < τ)
    (V E : Finset I) : (∑ F, retain s b τ μ V E F) ≤ μ E := by
  refine le_trans (b := ∑ F, raw b τ μ V E F) ?_ ?_
  · refine sum_le_sum ?_
    intro F _
    unfold retain
    split
    · exact le_rfl
    · exact raw_pos good hb ht _ _ _
  · rw [raw_mass μ b ht]
    split
    · exact good.pos _
    · exact le_rfl

theorem outside_zero (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V E F : Finset I)
    (h : ¬ F \ V ⊆ E) : retain s b τ μ V E F = 0 := by
  have hf : ¬ F ⊆ E ∪ V := by
    intro incl
    apply h
    intro i hi
    exact (mem_union.mp (incl (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  simp [retain,raw,hit,hf]

theorem next_integral (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V : Finset I)
    (f : Finset I → ℝ) :
    (∑ G, nextLaw s b τ μ V G * f G) =
    ∑ E, ∑ F, retain s b τ μ V E F * f (F \ V) := by
  simp only [nextLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro E _
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun F => F \ V)
    (fun _ _ => mem_univ _) (fun F => retain s b τ μ V E F * f (F \ V))]
  refine sum_congr rfl ?_
  intro G _
  refine sum_congr rfl ?_
  intro F hF
  rw [(mem_filter.mp hF).2]

theorem next_mass (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V : Finset I) :
    (∑ G, nextLaw s b τ μ V G) = ∑ E, ∑ F, retain s b τ μ V E F := by
  simpa using next_integral s b τ μ V (fun _ => 1)

theorem next_good (good : Good μ s r) (hb : 0 ≤ b) (ht : 0 < τ)
    (V : Finset I) : Good (nextLaw s b τ μ V) (s/2) r := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => retain_pos good hb ht _ _ _
  · rw [next_mass]
    exact le_trans (sum_le_sum fun E _ => retain_mass good hb ht V E) good.total
  · intro G nz
    by_contra h
    apply nz
    refine sum_eq_zero ?_
    intro E _
    refine sum_eq_zero ?_
    intro F hF
    unfold retain
    rw [(mem_filter.mp hF).2, if_neg h]
  · intro U
    have aux := residual_spread univ U V μ (retain s b τ μ V) r (good.codeg U)
      (fun _ _ _ _ => retain_pos good hb ht _ _ _)
      (fun E _ => retain_mass good hb ht V E)
      (fun E _ F _ => outside_zero s b τ μ V E F)
    have eq := next_integral s b τ μ V (fun G => if U ⊆ G then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at eq
    rw [eq]
    exact aux


theorem raw_upper (good : Good μ s r) (hb : 0 < b) (ht : 0 < τ)
    (V E F : Finset I) :
    raw b τ μ V E F ≤ (τ⁻¹ * μ F) * hit b F (E ∪ V) * μ E := by
  have pos := mul_nonneg (good.pos E)
    (mul_nonneg (good.pos F) (hit_pos hb.le F (E ∪ V)))
  unfold raw
  calc
    _ ≤ μ E * (μ F * hit b F (E ∪ V)) / τ := by
      split
      · exact div_nonneg pos ht.le
      · rename_i h
        exact div_le_div_of_nonneg_left pos ht (le_of_not_gt h)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem retain_upper (good : Good μ s r) (hb : 0 < b) (ht : 0 < τ)
    (V E F : Finset I) :
    retain s b τ μ V E F ≤ (τ⁻¹ * μ F) * (b⁻¹)^F.card * μ E := by
  refine le_trans (b := raw b τ μ V E F) ?_ ?_
  · unfold retain
    split
    · exact le_rfl
    · exact raw_pos good hb.le ht V E F
  · refine le_trans (raw_upper good hb ht V E F) ?_
    apply mul_le_mul_of_nonneg_right _ (good.pos E)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr ht.le) (good.pos F))
    unfold hit
    split
    · exact le_rfl
    · positivity

theorem one_proposal (good : Good μ s r) (hb : 0 < b) (ht : 0 < τ)
    {p : ℝ} (small : b ≤ p) (rate : r ≤ p) (r0 : 0 ≤ r)
    (V B F : Finset I) :
    (∑ E, retain s b τ μ V E F) * hit p (F \ V) B ≤
      τ⁻¹ * (p/b)^s * (μ F * hit p F (B ∪ V)) := by
  have hp := lt_of_lt_of_le hb small
  by_cases nz : μ F = 0
  · simp [retain,raw,nz]
  by_cases subset : F \ V ⊆ B
  · have incl : F ⊆ B ∪ V := by
      intro i hi
      by_cases hV : i ∈ V
      · exact mem_union_right _ hV
      · exact mem_union_left _ (subset (mem_sdiff.mpr ⟨hi,hV⟩))
    simp only [hit, if_pos subset, if_pos incl]
    have eq : (∑ E, retain s b τ μ V E F) =
        (∑ E with F \ V ⊆ E, retain s b τ μ V E F) := by
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro E _
      split
      · rfl
      · rename_i h
        exact outside_zero s b τ μ V E F h
    have rate' : r * p⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hp).mpr rate
    have eq' : p/b*p⁻¹ = b⁻¹ := by field_simp
    rw [eq]
    refine le_trans (deposit univ F V s μ (fun E => retain s b τ μ V E F) p⁻¹ (p/b) r
      (τ⁻¹ * μ F) (good.width F nz) (inv_nonneg.mpr hp.le) ((one_le_div hb).mpr small) r0
      (mul_nonneg (inv_nonneg.mpr ht.le) (good.pos F)) rate' (good.codeg _) ?_) ?_
    · intro E _ _
      rw [eq']
      exact retain_upper good hb ht V E F
    · exact le_of_eq (by ring)
  · rw [hit, if_neg subset, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (good.pos F) (hit_pos hp.le F _))

/-- Full mass comparison for an accepted posterior step, valid for any
future set B, including B chosen adaptively after the current trial. -/
theorem next_weight (good : Good μ s r) (hb : 0 < b) (ht : 0 < τ)
    {p : ℝ} (small : b ≤ p) (rate : r ≤ p) (r0 : 0 ≤ r)
    (V B : Finset I) :
    W p (nextLaw s b τ μ V) B ≤ τ⁻¹ * (p/b)^s * W p μ (B ∪ V) := by
  unfold W
  rw [next_integral s b τ μ V (fun G => hit p G B), sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro F _
  rw [← sum_mul]
  exact one_proposal good hb ht small rate r0 V B F


def longLoss (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V E F : Finset I) :=
  if s/2 < (F \ V).card then raw b τ μ V E F else 0

def lowLoss (b τ : ℝ) (μ : Finset I → ℝ) (V E : Finset I) :=
  if W b μ (E ∪ V) < τ then μ E else 0

def loss (s : ℕ) (b τ : ℝ) (μ : Finset I → ℝ) (V : Finset I) :=
  (∑ E, μ E) - ∑ G, nextLaw s b τ μ V G

theorem losses (s : ℕ) (b : ℝ) (ht : 0 < τ) (μ : Finset I → ℝ) (V : Finset I) :
    loss s b τ μ V =
      (∑ E, lowLoss b τ μ V E) + ∑ E, ∑ F, longLoss s b τ μ V E F := by
  unfold loss
  rw [next_mass, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro E _
  have both : (∑ F, longLoss s b τ μ V E F) + (∑ F, retain s b τ μ V E F) =
      ∑ F, raw b τ μ V E F := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro F _
    unfold longLoss retain
    by_cases d : (F \ V).card ≤ s/2
    · simp [d, not_lt.mpr d]
    · simp [d, lt_of_not_ge d]
  rw [sub_eq_iff_eq_add, add_assoc, both, raw_mass μ b ht]
  unfold lowLoss
  split <;> simp

theorem loss_pos (good : Good μ s r) (hb : 0 < b) (ht : 0 < τ)
    (V : Finset I) : 0 ≤ loss s b τ μ V := by
  rw [loss, next_mass]
  exact sub_nonneg.mpr (sum_le_sum fun E _ => retain_mass good hb.le ht V E)

theorem low_average (μ : Finset I → ℝ) (hb : 0 < b) (b1 : b ≤ 1) (ht : 0 < τ) :
    (∑ V, mass b V * ∑ E, lowLoss b τ μ V E) ≤ τ := by
  let f := fun U => if W b μ U < τ then (1:ℝ) else 0
  calc
    _ = ∑ E, μ E * ∑ V, mass b V * f (E ∪ V) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro E _
      refine sum_congr rfl ?_
      intro V _
      unfold lowLoss f
      split <;> ring
    _ = ∑ V, mass b V * (W b μ V * f V) := by
      simp_rw [fun E => planting b hb E f]
      simp only [W, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ V : Finset I, mass b V * τ := by
      refine sum_le_sum ?_
      intro V _
      apply mul_le_mul_of_nonneg_left _ (mass_pos hb.le b1 V)
      unfold f
      split
      · rename_i yes
        simpa using yes.le
      · simpa using ht.le
    _ = τ := by rw [← sum_mul, mass_one, one_mul]

omit [Fintype I] in
theorem hit_as_indicator (b : ℝ) (V E F : Finset I) :
    hit b F (E ∪ V) = (b⁻¹)^F.card * (if F \ E ⊆ V then 1 else 0) := by
  have iff₀ : F ⊆ E ∪ V ↔ F \ E ⊆ V := by
    constructor
    · intro h i hi
      exact (mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
    · intro h i hi
      by_cases e : i ∈ E
      · exact mem_union_left _ e
      · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi,e⟩))
  simp [hit,iff₀]

def overlapCost (s : ℕ) (b : ℝ) (J : Finset I) :=
  if s/2 < J.card then (b⁻¹)^J.card else (0:ℝ)

theorem long_one (good : Good μ s r) (hb : 0 < b) (b1 : b ≤ 1) (ht : 0 < τ)
    (E F : Finset I) :
    (∑ V, mass b V * longLoss s b τ μ V E F) ≤
      τ⁻¹ * μ E * (μ F * overlapCost s b (E ∩ F)) := by
  by_cases big : s/2 < (E ∩ F).card
  · have aux : ∀ V, longLoss s b τ μ V E F ≤
        (τ⁻¹ * μ F) * hit b F (E ∪ V) * μ E := by
      intro V
      apply le_trans _ (raw_upper good hb ht V E F)
      unfold longLoss
      split
      · exact le_rfl
      · exact raw_pos good hb.le ht _ _ _
    calc
      _ ≤ (τ⁻¹ * μ F) * μ E * (b⁻¹)^F.card *
          ∑ V, mass b V * if F \ E ⊆ V then 1 else 0 := by
        rw [mul_sum]
        refine sum_le_sum ?_
        intro V _
        refine le_trans (mul_le_mul_of_nonneg_left (aux V) (mass_pos hb.le b1 V)) ?_
        rw [hit_as_indicator]
        exact le_of_eq (by ring)
      _ = _ := by
        rw [prob_all, overlapCost, if_pos big]
        have card : F.card = (E ∩ F).card + (F \ E).card := by
          rw [inter_comm, add_comm, card_sdiff_add_card_inter]
        rw [card, pow_add, inv_pow b (F \ E).card]
        have nz := pow_ne_zero (F \ E).card hb.ne'
        field_simp
  · rw [overlapCost, if_neg big, mul_zero, mul_zero]
    refine le_of_eq (sum_eq_zero ?_)
    intro V _
    by_cases incl : F ⊆ E ∪ V
    · have ss : F \ V ⊆ E ∩ F := by
        intro i hi
        exact mem_inter.mpr ⟨(mem_union.mp (incl (mem_sdiff.mp hi).1)).resolve_right
          (mem_sdiff.mp hi).2, (mem_sdiff.mp hi).1⟩
      have no := not_lt.mpr (le_trans (card_le_card ss) (le_of_not_gt big))
      simp [longLoss,no]
    · simp [longLoss,raw,hit,incl]

noncomputable def cut (s : ℕ) : ℝ := (1/64)^s

theorem one_overlap (good : Good μ s r) (hb : 0 < b) (r0 : 0 ≤ r)
    (rate : r ≤ b*(1/8192)^2) (E : Finset I) (sz : E.card ≤ s) :
    (∑ F, μ F * overlapCost s b (E ∩ F)) ≤ (1/4096)^s := by
  have small : b⁻¹*r ≤ (1/8192)^2 := by rw [inv_mul_le_iff₀ hb]; exact rate
  have maps : ∀ F ∈ (univ : Finset (Finset I)), E ∩ F ∈ E.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_left
  calc
    _ = ∑ J ∈ E.powerset, (∑ F with E ∩ F = J, μ F) * overlapCost s b J := by
      rw [← sum_fiberwise_of_maps_to (g := fun F => E ∩ F) maps
        (fun F => μ F * overlapCost s b (E ∩ F))]
      refine sum_congr rfl ?_
      intro J _
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro F hF
      rw [(mem_filter.mp hF).2]
    _ ≤ ∑ _J ∈ E.powerset, (1/8192:ℝ)^s := by
      refine sum_le_sum ?_
      intro J _
      unfold overlapCost
      split
      · rename_i large
        have mass_bound : (∑ F with E ∩ F = J, μ F) ≤ r ^ J.card := by
          apply le_trans _ (good.codeg J)
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => good.pos F)
          intro F hF
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hF).2 ▸ inter_subset_right⟩
        calc
          _ ≤ r ^ J.card * (b⁻¹)^J.card :=
            mul_le_mul_of_nonneg_right mass_bound (by positivity)
          _ = (b⁻¹*r)^J.card := by rw [mul_comm, mul_pow]
          _ ≤ ((1/8192:ℝ)^2)^J.card :=
            pow_le_pow_left₀ (mul_nonneg (by positivity) r0) small _
          _ ≤ _ := by
            rw [← pow_mul]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      · rw [mul_zero]
        positivity
    _ ≤ _ := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc
        _ ≤ (2:ℝ)^s * (1/8192)^s := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) sz) (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num

theorem long_average (good : Good μ s r) (hb : 0 < b) (b1 : b ≤ 1)
    (r0 : 0 ≤ r) (rate : r ≤ b*(1/8192)^2) :
    (∑ V, mass b V * ∑ E, ∑ F, longLoss s b (cut s) μ V E F) ≤ cut s := by
  have ht : 0 < cut s := by unfold cut; positivity
  calc
    _ ≤ ∑ E, μ E * cut s := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum ?_
      intro E _
      rw [sum_comm]
      refine le_trans (sum_le_sum fun F _ => long_one good hb b1 ht E F) ?_
      rw [← mul_sum]
      by_cases nz : μ E = 0
      · simp [nz]
      refine le_trans (mul_le_mul_of_nonneg_left
        (one_overlap good hb r0 rate E (good.width E nz))
        (mul_nonneg (inv_nonneg.mpr ht.le) (good.pos E))) ?_
      unfold cut
      rw [mul_comm _ (μ E), mul_assoc, ← inv_pow, ← mul_pow]
      norm_num
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left ht.le good.total

/-- A complete finite bound on the two types of discarded mass. -/
theorem mean_loss (good : Good μ s r) (hb : 0 < b) (b1 : b ≤ 1)
    (r0 : 0 ≤ r) (rate : r ≤ b*(1/8192)^2) :
    (∑ V, mass b V * loss s b (cut s) μ V) ≤ 2 * cut s := by
  have ht : 0 < cut s := by unfold cut; positivity
  simp_rw [losses s b ht, mul_add, sum_add_distrib]
  rw [two_mul]
  exact add_le_add (low_average μ hb b1 ht) (long_average good hb b1 r0 rate)

def rejected (s : ℕ) (b : ℝ) (μ : Finset I → ℝ) (V : Finset I) : ℝ :=
  if (1/4:ℝ)^s < loss s b (cut s) μ V then 1 else 0

theorem reject_bound (good : Good μ s r) (hb : 0 < b) (b1 : b ≤ 1)
    (r0 : 0 ≤ r) (rate : r ≤ b*(1/8192)^2) :
    (∑ V, mass b V * rejected s b μ V) ≤ 2 * (1/16:ℝ)^s := by
  have ht : 0 < cut s := by unfold cut; positivity
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/4)^s)
  rw [sum_mul, mul_assoc 2, ← mul_pow]
  norm_num
  refine le_trans ?_ (mean_loss good hb b1 r0 rate)
  refine sum_le_sum ?_
  intro V _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_pos hb.le b1 V)
  unfold rejected
  split
  · rename_i h
    rw [one_mul]
    exact h.le
  · rw [zero_mul]
    exact loss_pos good hb ht V

end Shrink
end Spread16

namespace Spread16
open Finset
noncomputable section Retry
variable {I : Type*} [DecidableEq I] [Fintype I]

def allowance (u v : ℝ) (s l m : ℕ) : ℝ :=
  ((l : ℝ)+m)*u + (2*s+(m:ℝ))*v

def slack (s : ℕ) : ℝ := 4 - 3 * (1/2)^s

theorem slack_bounds (s : ℕ) : 1 ≤ slack s ∧ slack s ≤ 4 := by
  have pos := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s
  have up := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := s)
  unfold slack
  constructor <;> linarith

theorem slack_step {s : ℕ} (hs : 0 < s) :
    slack (s/2) + 2 * (1/16:ℝ)^s * (4^s * slack s) ≤ slack s := by
  by_cases h : s = 1
  · subst s; norm_num [slack]
  have side := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : s/2+1 ≤ s)
  have small := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : 2 ≤ s)
  rw [pow_succ] at side
  calc
    _ = slack (s/2) + 2 * ((1/2:ℝ)^s)^2 * slack s := by
      rw [mul_assoc 2, ← mul_assoc ((1/16:ℝ)^s), ← mul_pow,
          ← pow_mul, Nat.mul_comm s 2, pow_mul]
      norm_num
      ring
    _ ≤ slack (s/2) + 2 * ((1/2:ℝ)^s)^2 * 4 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slack_bounds s).2 (by positivity))
    _ ≤ _ := by
      unfold slack
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s]

theorem accept_budget {s l m : ℕ} {u v : ℝ} (hl : 0 < l)
    (hv : 0 ≤ v) :
    allowance u v (s/2) (l-1) m + (u+s*v) ≤ allowance u v s l m := by
  unfold allowance
  rw [Nat.cast_sub hl, Nat.cast_one]
  have hs : 2 * ((s/2:ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : 2*(s/2) ≤ s)
  nlinarith [mul_le_mul_of_nonneg_right hs hv]

theorem retry_budget {s l m : ℕ} {u v : ℝ} (hs : 0 < s) (hm : s ≤ m)
    (hu : 0 ≤ u) :
    allowance u v s l (m-s) + (u+s*v) ≤ allowance u v s l m := by
  unfold allowance
  rw [Nat.cast_sub hm]
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith [le_mul_of_one_le_left hu one]

theorem cost_budget {s : ℕ} {A p u v : ℝ} (hs : 0 < s) (ha : 1 ≤ A)
    (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) (cap : 256*p ≤ A*(s+1)*v) :
    (2*A)^(2*(s/2)) * ((cut s)⁻¹ * (p/(u+s*v))^s) ≤ A^(2*s) := by
  have a0 : 0 < A := by linarith
  have step : 64 * (p/(u+s*v)) ≤ A/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have one : (1:ℝ) ≤ s := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_right one (mul_nonneg a0.le hv.le),
      mul_nonneg a0.le hu.le]
  unfold cut
  rw [← inv_pow, ← mul_pow]
  norm_num
  calc
    _ ≤ (2*A)^s * (A/2)^s := by
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by linarith) (by omega)
      · apply pow_le_pow_left₀ (by positivity)
        convert step using 1
      · positivity
      · positivity
    _ = _ := by rw [← mul_pow, pow_mul]; ring_nf

theorem smaller_width {s : ℕ} {A p v : ℝ}
    (ha : 1 ≤ A) (hv : 0 < v) (cap : 256*p ≤ A*(s+1)*v) :
    256*p ≤ (2*A)*(((s/2:ℕ):ℝ)+1)*v := by
  have size : (s:ℝ)+1 ≤ 2*(((s/2:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : s+1 ≤ 2*(s/2+1))
  nlinarith [mul_le_mul_of_nonneg_right size (mul_nonneg (by linarith : 0 ≤ A) hv.le)]

omit [DecidableEq I] in
theorem keep_enough {s : ℕ} {μ ν : Finset I → ℝ} (hs : 0 < s)
    (mass : 1 - (1/4:ℝ)^s / 3 ≤ ∑ E, μ E)
    (lose : (∑ E, μ E) - ∑ E, ν E ≤ (1/4:ℝ)^s) :
    1 - (1/4:ℝ)^(s/2) / 3 ≤ ∑ E, ν E := by
  have side := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) (by omega : s/2+1 ≤ s)
  rw [pow_succ] at side
  linarith

def failure (p A : ℝ) (s : ℕ) (μ : Finset I → ℝ) (V : Finset I) : ℝ :=
  if A^(2*s) * W p μ V < 1/2 then 1 else 0

theorem W_pos {p r : ℝ} {s : ℕ} {μ : Finset I → ℝ}
    (good : Good μ s r) (hp : 0 < p) (V : Finset I) :
    0 ≤ W p μ V :=
  sum_nonneg fun F _ => mul_nonneg (good.pos F) (hit_pos hp.le F V)

theorem failed_mono {p A r : ℝ} {s : ℕ} {μ : Finset I → ℝ}
    (good : Good μ s r) (hp : 0 < p) (ha : 1 ≤ A) (V E : Finset I) :
    failure p A s μ (V ∪ E) ≤ failure p A s μ E := by
  have up : W p μ E ≤ W p μ (V ∪ E) := by
    refine sum_le_sum ?_
    intro F _
    apply mul_le_mul_of_nonneg_left _ (good.pos F)
    by_cases h : F ⊆ E
    · simp [hit,h,h.trans (subset_union_right (s₁ := V))]
    · rw [hit, if_neg h]
      exact hit_pos hp.le _ _
  unfold failure
  split
  · rename_i bad
    have less := lt_of_le_of_lt (mul_le_mul_of_nonneg_left up (pow_nonneg
      (le_trans zero_le_one ha) (2*s))) bad
    rw [if_pos less]
  · split <;> norm_num

theorem accept_failure {p A r u v : ℝ} {s : ℕ} {μ : Finset I → ℝ}
    (good : Good μ s r) (hp : 0 < p) (ha : 1 ≤ A) (hu : 0 < u) (hv : 0 < v)
    (r0 : 0 ≤ r) (rate : r ≤ p) (hs : 0 < s)
    (small : u+s*v ≤ p) (cap : 256*p ≤ A*(s+1)*v) (V E : Finset I) :
    failure p A s μ (V ∪ E) ≤
      failure p (2*A) (s/2) (nextLaw s (u+s*v) (cut s) μ V) E := by
  have bound := next_weight good (by positivity : 0 < u+s*v)
    (by unfold cut; positivity : 0 < cut s) small rate r0 V E
  rw [union_comm E V] at bound
  unfold failure
  split
  · rename_i bad
    have less := mul_le_mul_of_nonneg_left bound
      (pow_nonneg (by linarith : 0 ≤ 2*A) (2*(s/2)))
    rw [← mul_assoc] at less
    exact le_of_eq (if_pos (lt_of_le_of_lt (le_trans less
      (mul_le_mul_of_nonneg_right (cost_budget hs ha hp hu hv cap)
        (W_pos good hp (V ∪ E)))) bad)).symm
  · split <;> norm_num

theorem no_failure {p A r : ℝ} {μ : Finset I → ℝ}
    (good : Good μ 0 r) (enough : 1 - (1/4:ℝ)^0 / 3 ≤ ∑ E, μ E)
    (V : Finset I) : failure p A 0 μ V = 0 := by
  have eq : W p μ V = ∑ E, μ E := by
    refine sum_congr rfl ?_
    intro E _
    by_cases nz : μ E = 0
    · simp [nz]
    · have zero : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (good.width E nz))
      simp [zero,hit]
  unfold failure
  rw [eq, if_neg]
  norm_num
  linarith

/-- A finite induction for the sampling budget. The parameter l
bounds successful halvings, m pays the width of each retry. u+s*v is
the rate of the next trial. The potential A^(2s) bounds the accumulated
weight loss of all future successful trials. -/
theorem retry_induction (p r u v : ℝ) (hp : 0 < p) (p1 : p ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 ≤ r) (rp : r ≤ p)
    (rate : r ≤ u*(1/8192)^2)
    (μ : Finset I → ℝ) (s l m : ℕ) (A x : ℝ) (good : Good μ s r)
    (amount : 1 - (1/4:ℝ)^s / 3 ≤ ∑ E, μ E)
    (halves : s < 2^l) (ha : 1 ≤ A) (cap : 256*p ≤ A*(s+1)*v)
    (small : u+s*v ≤ p) (budget : allowance u v s l m ≤ x) (x1 : x ≤ 1) :
    (∑ V, mass x V * failure p A s μ V) * 4^m ≤ slack s := by
  by_cases zero : s = 0
  · subst s
    norm_num [no_failure good amount, slack]
  have hs : 0 < s := Nat.pos_of_ne_zero zero
  have hl : 0 < l := by
    by_contra! h
    have eq : l = 0 := by omega
    rw [eq,pow_zero] at halves
    omega
  let b := u+s*v
  let c := (x-b)/(1-b)
  have hb : 0 < b := by unfold b; positivity
  have hbudget := accept_budget (s:=s) (m:=m) (u:=u) hl hv.le
  have odd : b < 1 := by
    have more : 0 < allowance u v s l m - b := by
      have one : (1:ℝ) ≤ l := by exact_mod_cast hl
      unfold allowance b
      have plus := le_mul_of_one_le_left hu.le one
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hv.le,
          mul_pos (Nat.cast_pos.mpr hs) hv]
    linarith
  have bx : b ≤ x := by
    have nz : 0 ≤ allowance u v (s/2) (l-1) m := by unfold allowance; positivity
    unfold b
    linarith
  have c0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr odd.le)
  have c1 : c ≤ 1 := (div_le_one (sub_pos.mpr odd)).mpr (by linarith)
  have eq : x = b + (1-b)*c := by
    unfold c
    rw [mul_div_cancel₀ _ (sub_pos.mpr odd).ne']
    ring
  have after : x-b ≤ c := by nlinarith
  have rprice : r ≤ b*(1/8192)^2 :=
    le_trans rate (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (sq_nonneg _))
  have each (V : Finset I) :
      (∑ E, mass c E * failure p A s μ (V ∪ E)) * 4^m ≤
      slack (s/2) + rejected s b μ V * (4^s * slack s) := by
    unfold rejected
    split
    · rw [one_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (le_trans zero_le_one (slack_bounds _).1))
      by_cases can : s ≤ m
      · have ready : allowance u v s l (m-s) ≤ c := by
          have retry := retry_budget (l:=l) (v:=v) hs can hu.le
          apply le_trans _ after
          unfold b
          linarith
        have inductiveBound := retry_induction p r u v hp p1 hu hv hr rp rate
          μ s l (m-s) A c good amount halves ha cap small ready c1
        calc
          _ ≤ (∑ E, mass c E * failure p A s μ E) * 4^m := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (failed_mono good hp ha V E)
              (mass_pos c0 c1 E)
          _ = 4^s * ((∑ E, mass c E * failure p A s μ E) * 4^(m-s)) := by
            rw [← mul_assoc, mul_comm ((4:ℝ)^s), mul_assoc, ← pow_add, Nat.add_sub_of_le can]
          _ ≤ _ := mul_le_mul_of_nonneg_left inductiveBound (by positivity)
      · have prob : (∑ E, mass c E * failure p A s μ (V ∪ E)) ≤ 1 := by
          apply le_trans _ (mass_one (I:=I) c).le
          refine sum_le_sum ?_
          intro E _
          apply mul_le_of_le_one_right (mass_pos c0 c1 E)
          unfold failure
          split <;> norm_num
        calc
          _ ≤ 4^m := mul_le_of_le_one_left (by positivity) prob
          _ ≤ 4^s := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (slack_bounds _).1
    · rename_i ok
      rw [zero_mul,add_zero]
      have half : s/2 < 2^(l-1) := by
        have aux : 2^l = 2^(l-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hl]
        rw [aux] at halves
        omega
      have use' : u+((s/2:ℕ):ℝ)*v ≤ p := by
        refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hv.le)) small
        exact_mod_cast (by omega : s/2 ≤ s)
      have ready : allowance u v (s/2) (l-1) m ≤ c := by
        apply le_trans _ after
        unfold b
        linarith
      have inductiveBound := retry_induction p r u v hp p1 hu hv hr rp rate
        (nextLaw s b (cut s) μ V) (s/2) (l-1) m (2*A) c
        (next_good good hb.le (by unfold cut; positivity) V)
        (keep_enough hs amount (le_of_not_gt ok)) half (by linarith)
        (smaller_width ha hv cap) use' ready c1
      apply le_trans _ inductiveBound
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
        (accept_failure good hp ha hu hv hr rp hs small cap V E) (mass_pos c0 c1 E)
  rw [← union_law b c x eq (failure p A s μ), sum_mul]
  calc
    _ ≤ ∑ V, mass b V * (slack (s/2) + rejected s b μ V * (4^s * slack s)) := by
      refine sum_le_sum ?_
      intro V _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (each V) (mass_pos hb.le odd.le V)
    _ ≤ slack (s/2) + 2 * (1/16)^s * (4^s * slack s) := by
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, mass_one, one_mul]
      rw [mul_assoc _ ((4:ℝ)^s) (slack s), mul_assoc _ ((4:ℝ)^s) (slack s)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (reject_bound good hb odd.le hr rprice)
        (mul_nonneg (by positivity : (0:ℝ) ≤ 4^s) (le_trans zero_le_one (slack_bounds s).1)))
    _ ≤ _ := slack_step hs
termination_by l + m
decreasing_by all_goals omega
end Retry
end Spread16

namespace Spread16
open Finset
noncomputable section Main
variable {I Ω : Type*} [DecidableEq I] [Fintype I]

theorem round_ratio {w D : ℕ} (hw : 0 < w) :
    (((w:ℝ)+D)/w)^w ≤ (2:ℝ)^(w+D) := by
  let h := D/w+1
  have lower : D < h*w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_add_one _)
  have higher : h*w ≤ w+D := by
    unfold h
    rw [Nat.add_mul, one_mul]
    exact le_trans (Nat.add_le_add_right (Nat.div_mul_le_self D w) w) (Nat.add_comm D w).le
  have hpow : h+1 ≤ 2^h := Nat.lt_two_pow_self
  have cast : (D:ℝ) < (h:ℝ)*w := by exact_mod_cast lower
  have line : ((w:ℝ)+D)/w ≤ (h:ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ((2:ℝ)^h)^w := by
      refine pow_le_pow_left₀ (by positivity) (line.trans ?_) _
      exact_mod_cast hpow
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) higher

theorem initial_price {w D : ℕ} (hw : 0 < w) (hd : 0 < D) :
    (2048 * (((w:ℝ)+D)/w))^(2*w) * (1/2)^(24*(w+D)) ≤ 1/2 := by
  have upper : (2048 * (((w:ℝ)+D)/w))^w ≤ (2:ℝ)^(11*w+(w+D)) := by
    rw [pow_add, pow_mul 2 11, mul_pow]
    rw [show (2:ℝ)^11 = 2048 by norm_num]
    exact mul_le_mul_of_nonneg_left (round_ratio hw) (by positivity)
  let n := (11*w+(w+D))*2
  have first : (2048 * (((w:ℝ)+D)/w))^(2*w) ≤ (2:ℝ)^n := by
    rw [Nat.mul_comm 2 w, pow_mul]
    unfold n
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) upper _
  have second := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by unfold n; omega : n+1 ≤ 24*(w+D))
  refine le_trans (mul_le_mul first second (by positivity) (by positivity)) ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  norm_num

theorem initial_allowance {p W L : ℝ} {w l : ℕ}
    (hp : 0 < p) (hL : 1 ≤ L) (hW : L ≤ W) (hw : (w:ℝ) ≤ W)
    (hl : (l:ℝ) = L) :
    allowance (p/(8*L)) (p/(8*W)) w l (l+1) ≤ p := by
  have l0 : 0 < L := by linarith
  have w0 : 0 < W := by linarith
  unfold allowance
  rw [Nat.cast_add, Nat.cast_one, hl]
  calc
    _ ≤ 3*L*(p/(8*L)) + 4*W*(p/(8*W)) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right <;>
        first | positivity | linarith
    _ = 7*p/8 := by field_simp; ring
    _ ≤ _ := by linarith

/-- The product lower tail. No assumed coupling and no unspecified
constants. r is the reciprocal spread. -/
theorem weighted_product (p r : ℝ) (w D : ℕ) (μ : Finset I → ℝ)
    (hp : 0 < p) (p1 : p ≤ 1) (hr : 0 ≤ r)
    (hw : 0 < w) (hd : 0 < D)
    (rate : r * (2^29 * ((D + Nat.clog 2 w : ℕ):ℝ)) ≤ p)
    (good : Good μ w r) (total : ∑ E, μ E = 1) :
    (∑ V, if W p μ V < (1/2:ℝ)^(24*(w+D)) then mass p V else 0) ≤ (1/4:ℝ)^D := by
  let l := D + Nat.clog 2 w
  let L := (l:ℝ)
  let M := (w:ℝ)+D
  let A := 2048 * (M / w)
  let u := p/(8*L)
  let v := p/(8*M)
  have lpos : 0 < l := by unfold l; omega
  have hl : 1 ≤ L := by unfold L; exact_mod_cast lpos
  have hm : L ≤ M := by
    have hc : Nat.clog 2 w ≤ w :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold L l M
    exact_mod_cast (by omega : D + Nat.clog 2 w ≤ w + D)
  have l0 : 0 < L := by linarith
  have m0 : 0 < M := by linarith
  have w0 : (0:ℝ) < w := by positivity
  have hwM : (w:ℝ) ≤ M := by unfold M; simp
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have bound : r ≤ u*(1/8192)^2 := by
    unfold u
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change r * (2^29 * L) ≤ p at rate
    linarith
  have rate' : r ≤ p := by
    apply le_trans _ rate
    exact le_mul_of_one_le_right hr (by change 1 ≤ 2^29 * L; linarith)
  have count : w < 2^l := lt_of_le_of_lt (Nat.le_pow_clog (by decide : 1 < 2) w)
    (Nat.pow_lt_pow_right (by decide) (by unfold l; omega))
  have size : 1 ≤ A := by
    have h := (one_le_div w0).mpr hwM
    unfold A
    linarith
  have cap : 256*p ≤ A*(w+1)*v := by
    calc
      _ = A*w*v := by unfold A v; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one size)) hv.le
  have small : u+w*v ≤ p := by
    have h₁ : u ≤ p/8 := by
      unfold u
      exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
    have h₂ : (w:ℝ)*v ≤ p/8 := by
      unfold v
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hwM hp.le]
    linarith
  have budget : allowance u v w l (l+1) ≤ p := initial_allowance hp hl hm hwM rfl
  have main := retry_induction p r u v hp p1 hu hv hr rate' bound μ w l (l+1) A p good
    (by rw [total]; exact sub_le_self _ (by positivity)) count size cap small budget p1
  let P := ∑ V, mass p V * failure p A w μ V
  have nz : 0 ≤ P := by
    refine sum_nonneg ?_
    intro V _
    apply mul_nonneg (mass_pos hp.le p1 V)
    unfold failure
    split <;> norm_num
  have clean : P * 4^D ≤ 1 := by
    have up : P * 4^(D+1) ≤ 4 := le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by unfold l; omega : D+1 ≤ l+1)) nz) (main.trans (slack_bounds w).2)
    rw [pow_succ] at up
    linarith
  have claim : P ≤ (1/4:ℝ)^D := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    exact clean
  refine le_trans ?_ claim
  refine sum_le_sum ?_
  intro V _
  unfold failure
  split
  · rename_i tiny
    have less := lt_of_lt_of_le (mul_lt_mul_of_pos_left tiny
      (pow_pos (lt_of_lt_of_le zero_lt_one size) (2*w))) (initial_price hw hd)
    rw [if_pos less,mul_one]
  · exact mul_nonneg (mass_pos hp.le p1 V) (by split <;> norm_num)

omit [Fintype I] [DecidableEq I] in
theorem sure_bit_bound (X T : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool)
    (U M : Finset I) (k : ℕ)
    (law : BitLaw X μ Y U 1 k) (sub : M ⊆ U) (small : M.card ≤ k)
    (positive : ∀ x ∈ X, 0 ≤ μ x) (inside : T ⊆ X)
    (miss : ∀ x ∈ T, ∃ i ∈ M, Y x i = false) :
    (∑ x ∈ T, μ x) ≤ 0 := by
  let f := fun (_ : I) b => if b = true then (1:ℝ) else 0
  have total : (∑ x ∈ X, μ x) = 1 := by
    simpa using law ∅ (empty_subset U) (by simp) f
  have eq : (∑ x ∈ X, μ x * ∏ i ∈ M, f i (Y x i)) = 1 := by
    rw [law M sub small f]
    simp [f]
  have le1 (x : Ω) : (∏ i ∈ M, f i (Y x i)) ≤ 1 := by
    apply prod_le_one
    · intro i _
      unfold f
      split <;> norm_num
    · intro i _
      unfold f
      split <;> norm_num
  calc
    _ = ∑ x ∈ T, (μ x - μ x * ∏ i ∈ M, f i (Y x i)) := by
      refine sum_congr rfl ?_
      intro x hx
      obtain ⟨i,hi,h⟩ := miss x hx
      have zero : f i (Y x i) = 0 := by simp [f,h]
      rw [prod_eq_zero hi zero, mul_zero, sub_zero]
    _ ≤ ∑ x ∈ X, (μ x - μ x * ∏ i ∈ M, f i (Y x i)) := by
      refine sum_le_sum_of_subset_of_nonneg inside ?_
      intro x hx _
      exact sub_nonneg.mpr (mul_le_of_le_one_right (positive x hx) (le1 x))
    _ = 0 := by rw [sum_sub_distrib, total, eq, sub_self]

/-- The spread theorem for any finite coordinate type. μ is the
sampling measure, m is the witness law, and T is any event on which
each positive-mass witness has a missing coordinate. -/
theorem sunflower_trade (X T : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool)
    (m : Finset I → ℝ) (q R : ℝ) (w D k l z : ℕ)
    (hw : 0 < w) (hd : 0 < D) (hq : 0 < q) (q1 : q ≤ 1) (hR : 0 < R)
    (wide : w ≤ l) (cost : 25*w+26*(D+1) ≤ z*(l-w+1))
    (many : 2*l ≤ k)
    (rate : (2:ℝ)^(30+z) * ((D+1+Nat.clog 2 w:ℕ):ℝ) ≤ q*R)
    (prob : ∀ x ∈ X, 0 ≤ μ x)
    (law : BitLaw X μ Y univ q k)
    (positive : ∀ M, 0 ≤ m M)
    (total : ∑ M, m M = 1)
    (width : ∀ M, m M ≠ 0 → M.card ≤ w)
    (spread : ∀ S, (∑ M with S ⊆ M, m M) ≤ (R⁻¹)^S.card)
    (inside : T ⊆ X)
    (miss : ∀ M, m M ≠ 0 → ∀ x ∈ T, ∃ i ∈ M, Y x i = false) :
    (∑ x ∈ T, μ x) ≤ (1/4:ℝ)^D := by
  by_cases yes : q = 1
  · have ex : ∃ M, m M ≠ 0 := by
      by_contra! nil
      simp [nil] at total
    obtain ⟨M,nz⟩ := ex
    subst q
    exact le_trans (sure_bit_bound X T μ Y univ M k law (subset_univ M)
      (le_trans (width M nz) (by omega)) prob inside (miss M nz)) (by positivity)
  have qlt := lt_of_le_of_ne q1 yes
  let p := q/2^(z+1)
  let F := univ.filter fun M => m M ≠ 0
  have hp : 0 < p := by unfold p; positivity
  have ratio : 2^(z+1)*p = q := mul_div_cancel₀ _ (by positivity)
  have p1 : p ≤ 1 := by
    apply le_trans _ q1
    exact ratio ▸ le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  have bound : R⁻¹ * (2^29 * ((D+1+Nat.clog 2 w:ℕ):ℝ)) ≤ p := by
    rw [inv_mul_le_iff₀ hR]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(z+1) by positivity)
    rw [show 30+z = (z+1)+29 by omega, pow_add] at rate
    calc
      _ = _ := by rw [← mul_assoc]
      _ ≤ _ := rate
      _ = _ := by rw [mul_left_comm, ratio, mul_comm]
  have rb : R⁻¹ ≤ p := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) bound
    have aux : (1:ℝ) ≤ ((D+1+Nat.clog 2 w:ℕ):ℝ) := by exact_mod_cast (by omega :
      1 ≤ D+1+Nat.clog 2 w)
    linarith
  have good : Good m w R⁻¹ := ⟨positive,total.le,width,spread⟩
  have low := weighted_product p R⁻¹ w (D+1) m hp p1
    (by positivity) hw (by omega) bound good total
  have mass_eq (V : Finset I) :
      (∑ M ∈ F, m M * hitWeight p bit M V) = W p m V := by
    unfold F W
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro M _
    have iff₀ : (∀ i ∈ M, bit V i = true) ↔ M ⊆ V := by
      simp [bit, Finset.subset_iff]
    by_cases h : m M = 0
    · simp [h]
    · simp [h,hitWeight,hit,iff₀]
  have inF : ∀ M ∈ F, m M ≠ 0 := fun _ hM => (mem_filter.mp hM).2
  have spr : ∀ S, (∑ M ∈ F with S ⊆ M, m M) ≤ (R⁻¹)^S.card := by
    intro S
    refine le_trans ?_ (spread S)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun M _ _ => positive M)
    intro M hM
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hM).2⟩
  apply transfer_bits X T μ Y univ (mass p) bit univ F m q p R⁻¹ w D l z
    wide cost ratio hp qlt (by positivity) rb (fun M _ => subset_univ M)
    (fun M hM => width M (inF M hM)) (fun M _ => positive M) spr inside
    (fun M hM => miss M (inF M hM)) prob
    (fun S hS sz => law S hS (le_trans sz many))
    (fun V _ => mass_pos hp.le p1 V) (independent_product p)
  simp_rw [mass_eq]
  rw [← Nat.add_assoc] at low
  exact low


/-- The spread theorem for any finite coordinate type. μ is the
sampling measure, m is the witness law, and T is any event on which
each positive-mass witness has a missing coordinate. -/
theorem sunflower_miss (X T : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool)
    (m : Finset I → ℝ) (q R : ℝ) (w D k : ℕ)
    (hw : 0 < w) (hd : 0 < D) (hq : 0 < q) (q1 : q ≤ 1) (hR : 0 < R)
    (many : 52*(w+D+1) ≤ k)
    (rate : (2:ℝ)^31 * ((D+1+Nat.clog 2 w:ℕ):ℝ) ≤ q*R)
    (prob : ∀ x ∈ X, 0 ≤ μ x)
    (law : BitLaw X μ Y univ q k)
    (positive : ∀ M, 0 ≤ m M)
    (total : ∑ M, m M = 1)
    (width : ∀ M, m M ≠ 0 → M.card ≤ w)
    (spread : ∀ S, (∑ M with S ⊆ M, m M) ≤ (R⁻¹)^S.card)
    (inside : T ⊆ X)
    (miss : ∀ M, m M ≠ 0 → ∀ x ∈ T, ∃ i ∈ M, Y x i = false) :
    (∑ x ∈ T, μ x) ≤ (1/4:ℝ)^D := by
  exact sunflower_trade X T μ Y m q R w D k (26*(w+D+1)) 1 hw hd hq q1 hR
    (by omega) (by omega) (by omega) rate prob law positive total width spread inside miss

end Main
end Spread16

namespace Spread16
open Finset
noncomputable section Core
variable {I Ω : Type*} [DecidableEq I] [Fintype I]

def above (F : Finset (Finset I)) (J : Finset I) := F.filter fun M => J ⊆ M

def petal (G : Finset (Finset I)) (J B : Finset I) : ℝ :=
  ∑ M ∈ G, if M \ J = B then (G.card:ℝ)⁻¹ else 0

theorem petal_sum (G : Finset (Finset I)) (J S : Finset I) :
    (∑ B with S ⊆ B, petal G J B) =
    ((G.filter fun M => S ⊆ M \ J).card :ℝ) * (G.card:ℝ)⁻¹ := by
  unfold petal
  rw [sum_comm]
  calc
    _ = ∑ M ∈ G, if S ⊆ M \ J then (G.card:ℝ)⁻¹ else 0 := by
      refine sum_congr rfl ?_
      intro M _
      rw [sum_ite_eq]
      simp
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

omit [Fintype I] in
theorem petal_support (G : Finset (Finset I)) (J B : Finset I) (nz : petal G J B ≠ 0) :
    ∃ M ∈ G, M \ J = B := by
  by_contra! h
  exact nz (sum_eq_zero fun _ hM => if_neg (h _ hM))

/-- The subfamily depends only on F and R. Maximize the rescaled
containment count, which simultaneously proves all residual bounds. -/
theorem find_core (F : Finset (Finset I)) (w : ℕ) (R : ℝ)
    (width : ∀ M ∈ F, M.card ≤ w)
    (large : R^w < (F.card:ℝ)) (one : 1 < R) :
    ∃ (G : Finset (Finset I)) (J : Finset I), G ⊆ F ∧ 2 ≤ G.card ∧
      (∀ i, i ∈ J ↔ ∀ M ∈ G, i ∈ M) ∧
      (∑ B, petal G J B) = 1 ∧
      (∀ S, (∑ B with S ⊆ B, petal G J B) ≤ (R⁻¹)^S.card) := by
  have pos : 0 < R := by linarith
  let count := fun S => ((above F S).card:ℝ) * R^S.card
  obtain ⟨J,_,mx⟩ := univ.exists_max_image count ⟨∅,mem_univ _⟩
  let G := above F J
  have hJ : (F.card:ℝ) ≤ (G.card:ℝ) * R^J.card := by
    simpa [count,above,G] using mx ∅ (mem_univ _)
  have nz : 0 < (G.card:ℝ) := by
    by_contra! bad
    exact (lt_of_lt_of_le (by positivity : 0 < R^w)
      (large.trans_le hJ).le).not_ge (mul_nonpos_of_nonpos_of_nonneg bad (by positivity))
  have sub : G ⊆ F := filter_subset _ _
  have two : 2 ≤ G.card := by
    obtain ⟨M,hM⟩ := card_pos.mp (Nat.cast_pos.mp nz)
    have le := (card_le_card (mem_filter.mp hM).2).trans (width M (sub hM))
    by_contra! bad
    have le' : (G.card:ℝ) ≤ 1 := by exact_mod_cast (by omega : G.card ≤ 1)
    exact (large.trans_le hJ).not_ge ((mul_le_of_le_one_left (by positivity) le').trans
      (pow_le_pow_right₀ one.le le))
  have total : (∑ B, petal G J B) = 1 := by
    have h := petal_sum G J ∅
    simpa [mul_inv_cancel₀ nz.ne'] using h
  have spr : ∀ S, (∑ B with S ⊆ B, petal G J B) ≤ (R⁻¹)^S.card := by
    intro S
    rw [petal_sum, inv_pow]
    by_cases disj : Disjoint J S
    · let H := G.filter fun M => S ⊆ M \ J
      have sub' : H ⊆ above F (J ∪ S) := by
        intro M hM
        obtain ⟨inG,hs⟩ := mem_filter.mp hM
        exact mem_filter.mpr ⟨sub inG, union_subset (mem_filter.mp inG).2
          (Subset.trans hs sdiff_subset)⟩
      have aux : (H.card:ℝ) * R^(J ∪ S).card ≤ (G.card:ℝ) * R^J.card :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub')) (by positivity)).trans
          (mx _ (mem_univ _))
      rw [card_union_of_disjoint disj, pow_add, mul_comm (R^J.card), ← mul_assoc] at aux
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ nz (by positivity), one_mul]
      exact le_of_mul_le_mul_right aux (by positivity)
    · have nil : G.filter (fun M => S ⊆ M \ J) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro M hM
        exact disj (subset_sdiff.mp (mem_filter.mp hM).2).2.symm
      rw [nil,card_empty,Nat.cast_zero,zero_mul]
      positivity
  refine ⟨G,J,sub,two,?_,total,spr⟩
  intro i
  refine ⟨fun h M hM => (mem_filter.mp hM).2 h, ?_⟩
  intro all
  by_contra out
  have exact_one : G.filter (fun M => ({i} : Finset I) ⊆ M \ J) = G :=
    filter_true_of_mem fun M hM => singleton_subset_iff.mpr (mem_sdiff.mpr ⟨all M hM,out⟩)
  have hh := spr {i}
  rw [petal_sum, exact_one, mul_inv_cancel₀ nz.ne',card_singleton,pow_one] at hh
  exact (inv_lt_one_of_one_lt₀ one).not_ge hh

/-- The robust sunflower corollary. The same core works for every
sample law satisfying the specified independence and marginal. -/
theorem robust_subfamily (F : Finset (Finset I)) (q R : ℝ) (w D k : ℕ)
    (hw : 0 < w) (hd : 0 < D) (hq : 0 < q) (q1 : q ≤ 1)
    (many : 52*(w+D+1) ≤ k)
    (rate : (2:ℝ)^31 * ((D+1+Nat.clog 2 w:ℕ):ℝ) ≤ q*R)
    (width : ∀ M ∈ F, M.card ≤ w)
    (large : R^w < (F.card:ℝ)) :
    ∃ (G : Finset (Finset I)) (J : Finset I), G ⊆ F ∧ 2 ≤ G.card ∧
      (∀ i, i ∈ J ↔ ∀ M ∈ G, i ∈ M) ∧
      ∀ (X T : Finset Ω) (μ : Ω → ℝ) (Y : Ω → I → Bool),
        (∀ x ∈ X, 0 ≤ μ x) → BitLaw X μ Y univ q k → T ⊆ X →
        (∀ M ∈ G, ∀ x ∈ T, ∃ i ∈ M \ J, Y x i = false) →
        (∑ x ∈ T, μ x) ≤ (1/4:ℝ)^D := by
  have one : 1 < R := by
    have aux : (1:ℝ) ≤ ((D+1+Nat.clog 2 w:ℕ):ℝ) := by exact_mod_cast
      (by omega : 1 ≤ D+1+Nat.clog 2 w)
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith
  obtain ⟨G,J,sub,two,eq,total,spr⟩ := find_core F w R width large one
  refine ⟨G,J,sub,two,eq,?_⟩
  intro X T μ Y prob law inside miss
  apply sunflower_miss X T μ Y (petal G J) q R w D k hw hd hq q1 (by linarith)
    many rate prob law _ total _ spr inside
  · intro B nz
    obtain ⟨M,hM,rfl⟩ := petal_support G J B nz
    exact miss M hM
  · intro B
    unfold petal
    refine sum_nonneg ?_
    intro M _
    split <;> positivity
  · intro B nz
    obtain ⟨M,hM,rfl⟩ := petal_support G J B nz
    exact (card_le_card sdiff_subset).trans (width M (sub hM))

end Core
end Spread16
