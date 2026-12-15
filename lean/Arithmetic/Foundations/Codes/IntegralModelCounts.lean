import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Weighted model counts without division

The two size assertions below are specifications. The verified results concern
the finite identities in the construction, not its asymptotic size analysis.
Purely algebraic steps are separated from the claims about Boolean inputs.
-/

namespace IntegralModelCounts
open Finset
noncomputable section
open scoped Classical

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Clause (n : ℕ) := Finset (Fin n × Bool)
abbrev CNF (n : ℕ) := Finset (Clause n)
abbrev WeightPoly (n : ℕ) := MvPolynomial (Fin n × Bool) ℤ

variable {n : ℕ}

/-- A pair (i,b) is the literal satisfied when the bit at i is b. -/
def trueClause (x : Assignment n) (c : Clause n) : Prop :=
  ∃ l ∈ c, x l.1 = l.2

def satisfied (x : Assignment n) (F : CNF n) : Prop :=
  ∀ c ∈ F, trueClause x c

def failed (x : Assignment n) (F : CNF n) : CNF n :=
  F.filter fun c => ¬trueClause x c

theorem failed_eq_empty (x : Assignment n) (F : CNF n) :
    failed x F = ∅ ↔ satisfied x F := by
  simp [failed, satisfied, Finset.filter_eq_empty_iff]

def weight (x : Assignment n) : WeightPoly n :=
  ∏ i, MvPolynomial.X (i, x i)

def weightedModelCount (F : CNF n) : WeightPoly n :=
  ∑ x : Assignment n, if satisfied x F then weight x else 0

/-! ## The two size questions -/

inductive Gate (n i : ℕ)
  | zero | one | minusOne
  | input (a : Fin n × Bool)
  | add (a b : Fin i)
  | mul (a b : Fin i)

def Gate.value {i : ℕ} (z : Fin i → WeightPoly n) : Gate n i → WeightPoly n
  | .zero => 0
  | .one => 1
  | .minusOne => -1
  | .input a => MvPolynomial.X a
  | .add a b => z a + z b
  | .mul a b => z a * z b

/-- Each gate may read only outputs numbered strictly below it. -/
def hasCircuit (P : WeightPoly n) (bound : ℕ) : Prop :=
  ∃ s ≤ bound, ∃ (g : (i : Fin s) → Gate n i.val) (z : Fin s → WeightPoly n)
    (out : Fin s), z out = P ∧
      ∀ i : Fin s, z i = (g i).value fun j => z (Fin.castLE (le_of_lt i.isLt) j)

/-- 2^(n/d) for every fixed positive integer d is equivalent to the
usual quantification over all positive real exponential rates. -/
def subexponential (task : ℕ → ℕ → Prop) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n₀ : ℕ, ∀ n ≥ n₀, task n (2 ^ (n / d))

/-- Szeider, version 2, §7(5). Inputs count as gates. -/
def szeiderQuestionFive : Prop :=
  subexponential fun n bound => ∀ F : CNF n, (∀ c ∈ F, c.card ≤ 3) →
    hasCircuit (weightedModelCount F) bound

/-- A topologically ordered circuit. Its first n wires are inputs. -/
structure BinaryCircuit (n s : ℕ) where
  left : (i : Fin s) → Fin (n + i.val)
  right : (i : Fin s) → Fin (n + i.val)
  table : Fin s → Bool → Bool → Bool
  output : Fin (n + s)

def BinaryCircuit.accepts {s : ℕ} (C : BinaryCircuit n s) (x : Assignment n) : Prop :=
  ∃ z : Assignment (n + s),
    (∀ i, z (Fin.castAdd s i) = x i) ∧
    (∀ i : Fin s, z (Fin.natAdd n i) =
      C.table i (z (Fin.castLE (Nat.add_le_add_left (le_of_lt i.isLt) n) (C.left i)))
        (z (Fin.castLE (Nat.add_le_add_left (le_of_lt i.isLt) n) (C.right i)))) ∧
    z C.output = true

/-- Each copy of a CNF requires one wire to the output, plus a wire from
each clause to the conjunction and one wire for each occurrence. -/
def wireCount (F : CNF n) : ℕ := 1 + ∑ c ∈ F, (1 + c.card)

def hasModOfCNFs (q bound : ℕ) (p : Assignment n → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → CNF n) (copies : ι → ℕ),
    (∑ j, copies j * wireCount (F j)) ≤ bound ∧
    ∀ x, p x ↔ (∑ j, if satisfied x (F j) then (copies j : ZMod q) else 0) = 0

/-- A strengthening of Chukhin's fixed-depth question (§6).
A single modulus gate over CNFs suffices in the paper's statement. -/
def chukhinDepthThree : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ c : ℕ, subexponential fun n bound =>
    ∀ s ≤ c * n, ∀ C : BinaryCircuit n s, hasModOfCNFs q bound C.accepts

/-! ## Truncation after the integer tests -/

variable {ι : Type} [DecidableEq ι]

/-- Once all large failure sets are killed it is safe to stop inclusion
and exclusion early. The value at a small nonempty set is unrestricted. -/
theorem truncatedCancellation (B : ℕ) (F : Finset ι) (P : ℤ)
    (atZero : F = ∅ → P = 1) (killed : B < F.card → P = 0) :
    P * (∑ I ∈ F.powerset with I.card ≤ B, (-1 : ℤ) ^ I.card) =
      if F = ∅ then 1 else 0 := by
  by_cases empty : F = ∅
  · simp [empty, atZero empty, Finset.sum_filter]
  rw [if_neg empty]
  by_cases high : B < F.card
  · rw [killed high, zero_mul]
  rw [Finset.filter_true_of_mem (fun I hI => (card_le_card (mem_powerset.mp hI)).trans
    (le_of_not_gt high))]
  have expand := Finset.prod_one_add (f := fun _ : ι => (-1 : ℤ)) F
  simp only [prod_const] at expand
  rw [← expand]
  have pos : 0 < F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  simp [ne_of_gt pos]

/-- The output is the formal polynomial over the integers, including both
weights of each unused variable. -/
theorem weightedCompression (B : ℕ) (F : CNF n) (P : Assignment n → ℤ)
    (atZero : ∀ x, satisfied x F → P x = 1)
    (killed : ∀ x, B < (failed x F).card → P x = 0) :
    (∑ x : Assignment n, (↑(P x *
      ∑ I ∈ (failed x F).powerset with I.card ≤ B, (-1 : ℤ) ^ I.card) : WeightPoly n)
        * weight x) = weightedModelCount F := by
  unfold weightedModelCount
  apply sum_congr rfl
  intro x _
  rw [truncatedCancellation B (failed x F) (P x)
    (fun h => atZero x ((failed_eq_empty x F).mp h)) (killed x)]
  by_cases h : satisfied x F <;> simp [failed_eq_empty, h]

/-! ## Boolean finite differences in the occurrence positions -/

/-- On a monomial, a mixed difference detects precisely its support. -/
theorem differenceOnMonomial (S T : Finset ι) :
    (∑ U ∈ S.powerset, if T ⊆ U then (-1 : ℤ) ^ (S.card - U.card) else 0) =
    if T = S then 1 else 0 := by
  by_cases eq : T = S
  · subst T
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
    · simp
    · intro U hU hn
      exact if_neg fun h => hn (Subset.antisymm (mem_powerset.mp hU) h)
  rw [if_neg eq]
  by_cases sub : T ⊆ S
  · obtain ⟨a, ha, ht⟩ := Finset.exists_of_ssubset (show T ⊂ S from
        ⟨sub, fun h => eq (Subset.antisymm sub h)⟩)
    -- Pair a set missing a with the set obtained by inserting a.
    let A := S.erase a
    have ha' : a ∉ A := notMem_erase _ _
    have restore : S = insert a A := (insert_erase ha).symm
    rw [restore, sum_powerset_insert ha', ← sum_add_distrib]
    apply sum_eq_zero
    intro U hu
    have us := mem_powerset.mp hu
    have hu' : a ∉ U := fun h => ha' (us h)
    have test : T ⊆ insert a U ↔ T ⊆ U := by
      refine ⟨fun h i hi => ?_, fun h => h.trans (subset_insert _ _)⟩
      rcases mem_insert.mp (h hi) with rfl | h
      · exact (ht hi).elim
      · exact h
    simp only [test, card_insert_of_notMem ha', card_insert_of_notMem hu']
    have le := card_le_card us
    have diff : A.card + 1 - U.card = (A.card + 1 - (U.card + 1)) + 1 := by omega
    by_cases h : T ⊆ U <;> simp [h, diff, pow_succ]
  · exact sum_eq_zero fun U hU => if_neg fun h => sub (h.trans (mem_powerset.mp hU))

/-- Here X is the set of one-positions in the input. Distinct monomials
may have the same support, as happens after taking powers. -/
theorem reconstructOnBits {γ : Type} (terms : Finset γ) (support : γ → Finset ι)
    (coefficient : γ → ℤ) (X : Finset ι) (bound : ℕ)
    (low : ∀ a ∈ terms, (support a).card ≤ bound) :
    (∑ S ∈ X.powerset with S.card ≤ bound, ∑ U ∈ S.powerset,
      (-1 : ℤ) ^ (S.card - U.card) *
      ∑ a ∈ terms, if support a ⊆ U then coefficient a else 0) =
    ∑ a ∈ terms, if support a ⊆ X then coefficient a else 0 := by
  simp only [mul_sum, mul_ite, mul_zero]
  simp_rw [show ∀ S : Finset ι,
      (∑ U ∈ S.powerset, ∑ a ∈ terms, if support a ⊆ U then
          (-1 : ℤ) ^ (S.card - U.card) * coefficient a else 0) =
      ∑ a ∈ terms, ∑ U ∈ S.powerset, if support a ⊆ U then
          (-1 : ℤ) ^ (S.card - U.card) * coefficient a else 0 from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have inner (S : Finset ι) : (∑ U ∈ S.powerset, if support a ⊆ U then
        (-1 : ℤ) ^ (S.card - U.card) * coefficient a else 0) =
      if support a = S then coefficient a else 0 := by
    simpa only [sum_mul, ite_mul, zero_mul, one_mul] using
      congrArg (fun k => k * coefficient a) (differenceOnMonomial S (support a))
  simp_rw [inner]
  rw [sum_ite_eq]
  simp [low a ha]


/-! ## Conditional expectations for the integer tests -/

def meanSquare (A p : ℚ) (draws : ℕ) : ℚ :=
  (1 - A)^2 + (2*A - 1) * draws * p + (draws : ℚ) * (draws - 1) * p^2

theorem remainingDraw (A p : ℚ) (d : ℕ) :
    (1 - p) * meanSquare A p d + p * meanSquare (A + 1) p d =
      meanSquare A p (d + 1) := by
  unfold meanSquare
  push_cast
  ring

theorem rowContracts (p : ℚ) (L : ℕ) (pos : 0 ≤ p) (small : L * p ≤ (1 : ℚ)/2) :
    0 ≤ meanSquare 0 p L ∧ meanSquare 0 p L ≤ 1 - (L : ℚ) * p / 2 := by
  unfold meanSquare
  have h : 0 ≤ (L : ℚ) * (L - 1) * p^2 := by
    by_cases e : L = 0
    · simp [e]
    have hL : (1 : ℚ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hL)) (sq_nonneg _)
  constructor
  · nlinarith
  · have h1 := mul_le_mul_of_nonneg_left small (show 0 ≤ (L : ℚ) * p by positivity)
    nlinarith [show 0 ≤ (L : ℚ) * p^2 by positivity]

/-- The stage weight uses 8μ = 4T/H. This bound includes the whole
constant 1024 in the number of rows. -/
theorem stageFactor (m : ℕ) (μ f : ℚ)
    (low : 0 ≤ μ) (high : μ ≤ 1/2) (nonneg : 0 ≤ f) (gain : f ≤ 1 - μ/2) :
    f^(1024*m) * (1 + (8*μ)^(8*m)) ≤ 2 := by
  by_cases small : μ < 1/16
  · have one := pow_le_pow_left₀ nonneg (show f ≤ 1 by linarith) (1024*m)
    have two := pow_le_pow_left₀ (show 0 ≤ 8*μ by positivity)
      (show 8*μ ≤ 1 by linarith) (8*m)
    simp only [one_pow] at one two
    nlinarith [mul_le_mul_of_nonneg_left two (pow_nonneg nonneg (1024*m))]
  have upper : f ≤ 31/32 := by linarith
  have f32 : f^32 ≤ 1/2 :=
    (pow_le_pow_left₀ nonneg upper 32).trans (by norm_num)
  have h : f^1024 * 4^8 ≤ 1 := by
    rw [show 1024 = 32 * 32 by rfl, pow_mul]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg nonneg 32) f32 32)
      (show (0 : ℚ) ≤ 4^8 by positivity)).trans (by norm_num)
  have hf := pow_le_pow_left₀ nonneg (show f ≤ 1 by linarith) (1024*m)
  have hb := pow_le_pow_left₀ (mul_nonneg (pow_nonneg nonneg 1024) (pow_nonneg (by norm_num : (0:ℚ) ≤ 4) 8)) h m
  rw [mul_pow, ← pow_mul, ← pow_mul, one_pow] at hb
  rw [one_pow] at hf
  have hμ := pow_le_pow_left₀ (show 0 ≤ 8*μ by positivity) (show 8*μ ≤ 4 by linarith) (8*m)
  rw [mul_add, mul_one, show (2 : ℚ) = 1 + 1 by norm_num]
  exact add_le_add hf ((mul_le_mul_of_nonneg_left hμ (pow_nonneg nonneg (1024*m))).trans hb)


variable {α β : Type} [Fintype α] [Fintype β] [Nonempty β]

/-- A conditional mean is realized or improved by some actual choice. -/
theorem chooseByAverage (score : β → ℚ) (bound : ℚ)
    (avg : ∑ j, score j = Fintype.card β * bound) : ∃ j, score j ≤ bound := by
  by_contra! bad
  have less := sum_lt_sum_of_nonempty (s := (univ : Finset β)) univ_nonempty
      (f := fun _ => bound) (g := score) fun j _ => bad j
  simp [avg] at less

def hits (draw : β → α → Bool) (row : List β) (x : α) : ℤ :=
  (row.map fun j => if draw j x then (1 : ℤ) else 0).sum

/-- Pick a whole row one draw at a time. The same index may be chosen
more than once. A draw in the paper specifies both the index and the coin. -/
theorem chooseRow (draw : β → α → Bool) (p : α → ℚ)
    (frequency : ∀ x, (∑ j, if draw j x then (1 : ℚ) else 0) =
      Fintype.card β * p x)
    (w A : α → ℚ) (L : ℕ) :
    ∃ row : List β, row.length = L ∧
      ∑ x, w x * (1 - (A x + hits draw row x))^2 ≤
      ∑ x, w x * meanSquare (A x) (p x) L := by
  induction L generalizing A with
  | zero => exact ⟨[], rfl, by simp [hits, meanSquare]⟩
  | succ L ih =>
    let bit (j : β) (x : α) := if draw j x then (1 : ℚ) else 0
    let next (j : β) (x : α) := meanSquare (A x + bit j x) (p x) L
    have mean (x : α) : ∑ j, next j x =
        Fintype.card β * meanSquare (A x) (p x) (L+1) := by
      let z := meanSquare (A x) (p x) L
      let o := meanSquare (A x + 1) (p x) L
      have step (j : β) : next j x = z + bit j x * (o-z) := by
        by_cases h : draw j x <;> simp [next, bit, z, o, h]
      simp_rw [step]
      have average : ∑ j, bit j x = Fintype.card β * p x := frequency x
      rw [sum_add_distrib, ← sum_mul, average, ← remainingDraw, sum_const, card_univ,
        nsmul_eq_mul]
      dsimp [z, o]
      ring
    let score (j : β) := ∑ x, w x * next j x
    have avg : ∑ j, score j = Fintype.card β *
        ∑ x, w x * meanSquare (A x) (p x) (L + 1) := by
      unfold score
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, mean, mul_left_comm]
    obtain ⟨j, hj⟩ := chooseByAverage score _ avg
    obtain ⟨row, length, result⟩ := ih (fun x => A x + bit j x)
    refine ⟨j :: row, by simp [length], le_trans ?_ hj⟩
    simpa [hits, next, score, bit, add_assoc] using result


def tests (draw : β → α → Bool) (rows : List (List β)) (x : α) : ℤ :=
  (rows.map fun row => 1 - hits draw row x).prod

omit [Fintype α] [Fintype β] [Nonempty β] in
theorem tests_at_zero (draw : β → α → Bool) (rows : List (List β)) (x : α)
    (ok : ∀ j, draw j x = false) : tests draw rows x = 1 := by
  have hz (row : List β) : hits draw row x = 0 := by
    induction row <;> simp_all [hits]
  induction rows <;> simp_all [tests]

/-- Repeating the previous argument gives a product of rows. We can
absorb the mean of all unchosen rows into the weights at each step. -/
theorem chooseRows (draw : β → α → Bool) (p : α → ℚ)
    (frequency : ∀ x, (∑ j, if draw j x then (1 : ℚ) else 0) =
      Fintype.card β * p x) (w : α → ℚ) (L m : ℕ) :
    ∃ rows : List (List β), rows.length = m ∧ (∀ r ∈ rows, r.length = L) ∧
      ∑ x, w x * (tests draw rows x : ℚ)^2 ≤
      ∑ x, w x * meanSquare 0 (p x) L ^ m := by
  induction m generalizing w with
  | zero => exact ⟨[], rfl, by simp, by simp [tests]⟩
  | succ m ih =>
    let f (x : α) := meanSquare 0 (p x) L
    obtain ⟨row, length, best⟩ := chooseRow draw p frequency
      (fun x => w x * f x ^ m) (fun _ => 0) L
    obtain ⟨tail, number, lengths, later⟩ :=
      ih (fun x => w x * (1 - (hits draw row x : ℚ))^2)
    refine ⟨row :: tail, by simp [number], by simp [length]; exact lengths, ?_⟩
    apply le_trans _ (le_trans later _)
    · refine le_of_eq (sum_congr rfl ?_)
      intro x _
      simp only [tests, List.map_cons, List.prod_cons]
      push_cast
      ring
    · apply le_trans _ (le_trans best _)
      · refine le_of_eq (sum_congr rfl ?_)
        intro x _
        dsimp [f]
        ring
      · refine le_of_eq (sum_congr rfl ?_)
        intro x _
        dsimp [f]
        rw [pow_succ, mul_assoc]

/-- Nonzero integer residuals contribute at least one square.
This is the step that would fail for arbitrarily small rational residuals. -/
theorem killedByPotential (m : ℕ) (P : α → ℤ) (μ : α → ℚ)
    (nonneg : ∀ x, 0 ≤ μ x)
    (small : ∑ x, (P x : ℚ)^2 * (1 + (8 * μ x)^(8*m)) < 2^(8*m))
    (x : α) (large : 1/4 ≤ μ x) : P x = 0 := by
  by_contra notZero
  have one : (1 : ℚ) ≤ (P x : ℚ)^2 := by
    have hi : (1 : ℤ) ≤ P x ^ 2 := by
      rcases lt_or_gt_of_ne notZero with h | h
      · have : P x ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ P x := by omega
        nlinarith
    exact_mod_cast hi
  have weight := pow_le_pow_left₀ (show (0:ℚ) ≤ 2 by norm_num)
    (show 2 ≤ 8 * μ x by linarith) (8*m)
  have bound : (P x : ℚ)^2 * (1 + (8 * μ x)^(8*m)) < 2^(8*m) :=
    lt_of_le_of_lt (single_le_sum (f := fun i => (P i : ℚ)^2 * (1 + (8 * μ i)^(8*m)))
      (fun i _ => by have := nonneg i; positivity) (mem_univ x)) small
  have μ0 := nonneg x
  apply not_le.mpr bound
  exact weight.trans ((le_add_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1)).trans
    (le_mul_of_one_le_left (by positivity) one))

/-- One whole dyadic stage. Here p(x) is the probability of one
retained failure on one draw. The cutoff Lp ≤ 1/2 is halved. -/
theorem halveCutoff (draw : β → α → Bool) (p : α → ℚ)
    (frequency : ∀ x, (∑ j, if draw j x then (1 : ℚ) else 0) =
      Fintype.card β * p x) (pos : ∀ x, 0 ≤ p x)
    (P : α → ℤ) (L m : ℕ)
    (old : ∀ x, 1/2 < L * p x → P x = 0)
    (budget : 2 * (∑ x, (P x : ℚ)^2) < 2^(8*m)) :
    ∃ rows : List (List β), rows.length = 1024*m ∧ (∀ r ∈ rows, r.length = L) ∧
     (∑ x, ((P x * tests draw rows x : ℤ) : ℚ)^2) ≤ 2 * ∑ x, (P x : ℚ)^2 ∧
     (∀ x, 1/4 ≤ L * p x → P x * tests draw rows x = 0) := by
  let μ (x : α) := (L : ℚ) * p x
  have μpos (x : α) : 0 ≤ μ x := mul_nonneg (Nat.cast_nonneg L) (pos x)
  let w (x : α) := (P x : ℚ)^2 * (1 + (8*μ x)^(8*m))
  obtain ⟨rows, count, length, score⟩ := chooseRows draw p frequency w L (1024*m)
  let new (x : α) := P x * tests draw rows x
  have total : (∑ x, (new x : ℚ)^2 * (1 + (8*μ x)^(8*m))) ≤
      2 * ∑ x, (P x : ℚ)^2 := by
    apply le_trans _ (le_trans score _)
    · refine le_of_eq (sum_congr rfl ?_)
      intro x _
      dsimp [new, w]
      push_cast
      ring
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases within : μ x ≤ 1/2
      · obtain ⟨hf, gain⟩ := rowContracts (p x) L (pos x) within
        have h := stageFactor m (μ x) (meanSquare 0 (p x) L) (μpos x) within hf gain
        unfold w
        rw [mul_assoc, mul_comm (1 + _), mul_comm (2 : ℚ)]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
      · simp [w, old x (lt_of_not_ge within)]
  refine ⟨rows, count, length, le_trans ?_ total,
    killedByPotential m new μ μpos (lt_of_le_of_lt total budget)⟩
  apply sum_le_sum
  intro x _
  have := μpos x
  exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

omit [Fintype α] [Fintype β] [Nonempty β] in
theorem tests_append (draw : β → α → Bool) (a b : List (List β)) (x : α) :
    tests draw (a ++ b) x = tests draw a x * tests draw b x := by
  simp [tests]

/-- After j stages at most 1024 n j rows have been used. The proof
starts from the empty product so that every assignment weighs one. -/
theorem dyadicTests (draw : β → α → Bool) (p : α → ℚ)
    (frequency : ∀ x, (∑ a, if draw a x then (1 : ℚ) else 0) =
      Fintype.card β * p x)
    (pos : ∀ x, 0 ≤ p x) (half : ∀ x, p x ≤ 1/2)
    (hα : Fintype.card α ≤ 2^n) (j : ℕ) (hj : j ≤ n) :
    ∃ rows : List (List β), rows.length = 1024*n*j ∧
      (∀ r ∈ rows, r.length ≤ 2^j) ∧
      (∑ x, (tests draw rows x : ℚ)^2) ≤ 2^(n+j) ∧
      (∀ x, 1/2 < (2:ℚ)^j * p x → tests draw rows x = 0) := by
  induction j with
  | zero =>
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · simpa [tests] using (show (Fintype.card α : ℚ) ≤ 2^n by exact_mod_cast hα)
    · intro x large
      simp only [pow_zero, one_mul] at large
      exact (not_lt.mpr (half x) large).elim
  | succ j ih =>
    obtain ⟨rows, count, lengths, score, cutoff⟩ := ih (by omega)
    have budget : 2 * (∑ x, (tests draw rows x : ℚ)^2) < 2^(8*n) := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left score (by norm_num))
      rw [← pow_succ']
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    obtain ⟨fresh, count', lengths', score', cutoff'⟩ :=
      halveCutoff draw p frequency pos (tests draw rows) (2^j) n
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using cutoff) budget
    refine ⟨rows ++ fresh, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, count, count', Nat.mul_succ]
    · intro r hr
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))
      rcases List.mem_append.mp hr with h | h
      · exact lengths _ h
      · exact le_of_eq (lengths' _ h)
    · simp only [tests_append]
      exact score'.trans (by rw [← Nat.add_assoc, pow_succ']; gcongr)
    · intro x large
      rw [tests_append]
      apply cutoff'
      push_cast
      rw [pow_succ', mul_assoc] at large
      linarith


/-- A draw from clauses includes a separate decision to retain the bit. -/
def clauseDraw (F : CNF n) (j : F × Bool) (x : Assignment n) : Bool :=
  j.2 && decide (¬trueClause x j.1.val)

theorem countDraws (F : CNF n) (x : Assignment n) :
    (∑ j : F × Bool, if clauseDraw F j x then (1 : ℚ) else 0) = (failed x F).card := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, clauseDraw, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    if_false, add_zero, decide_eq_true_eq]
  rw [Finset.univ_eq_attach, Finset.sum_attach F (fun c => if ¬trueClause x c then (1 : ℚ) else 0),
    Finset.sum_boole]
  rfl

/-- The finite compression theorem. There are no assumptions on the
incidence pattern of the clauses. Each row specifies an integer test.
All solutions contribute their actual monomials, in characteristic zero. -/
theorem existsWeightedCompression (F : CNF n) (hne : F.Nonempty)
    (B j : ℕ) (hj : j ≤ n) (enough : F.card < 2^j * (B+1)) :
    ∃ rows : List (List (F × Bool)), rows.length = 1024*n*j ∧
      (∀ r ∈ rows, r.length ≤ 2^j) ∧
      (∑ x : Assignment n, (↑(tests (clauseDraw F) rows x *
       ∑ I ∈ (failed x F).powerset with I.card ≤ B, (-1 : ℤ) ^ I.card) : WeightPoly n)
         * weight x) = weightedModelCount F := by
  letI : Nonempty F := hne.to_subtype
  let p (x : Assignment n) := ((failed x F).card : ℚ) / (F.card * 2)
  have hF : (0 : ℚ) < F.card := by exact_mod_cast Finset.card_pos.mpr hne
  have freq (x : Assignment n) :
      (∑ a, if clauseDraw F a x then (1 : ℚ) else 0) =
      Fintype.card (F × Bool) * p x := by
    rw [countDraws, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    unfold p
    push_cast
    field_simp
  have half (x : Assignment n) : p x ≤ 1/2 := by
    unfold p
    rw [div_le_iff₀ (by positivity)]
    have h : ((failed x F).card : ℚ) ≤ F.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ F)
    linarith
  obtain ⟨rows, count, lengths, _, cutoff⟩ :=
    dyadicTests (clauseDraw F) p freq (fun x => by unfold p; positivity) half
      (by simp [Assignment]) j hj
  refine ⟨rows, count, lengths, weightedCompression B F _ ?_ ?_⟩
  · intro x ok
    apply tests_at_zero
    intro j
    simp [clauseDraw, ok j.1.val j.1.property]
  · intro x many
    apply cutoff
    have h : F.card < 2^j * (failed x F).card :=
      lt_of_lt_of_le enough (Nat.mul_le_mul_left _ many)
    have hq : (F.card : ℚ) < 2^j * (failed x F).card := by exact_mod_cast h
    unfold p
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith

/-! ## One modular gate over CNFs -/

/-- Forbid the assignment b on the coordinates of S. -/
def exclude (S : Finset (Fin n)) (b : S → Bool) : Clause n :=
  univ.image fun i : S => (i.val, !b i)

def restrict (S : Finset (Fin n)) (x : Assignment n) : S → Bool :=
  fun i => x i.val

theorem satisfies_exclude (S : Finset (Fin n)) (b : S → Bool) (x : Assignment n) :
    trueClause x (exclude S b) ↔ restrict S x ≠ b := by
  constructor
  · rintro ⟨l, h, e⟩ eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (Bool.eq_not_iff.mp e) (congrFun eq i)
  · intro h
    obtain ⟨i, ne⟩ := Function.ne_iff.mp h
    exact ⟨_, mem_image_of_mem _ (mem_univ i), Bool.eq_not_iff.mpr ne⟩

variable {q : ℕ}

def localCNF (S : Finset (Fin n)) (table : (S → Bool) → ZMod q) (a : ZMod q) : CNF n :=
  (univ.filter fun b => table b ≠ a).image (exclude S)

theorem localCNF_correct (S : Finset (Fin n)) (table : (S → Bool) → ZMod q)
    (a : ZMod q) (x : Assignment n) :
    satisfied x (localCNF S table a) ↔ table (restrict S x) = a := by
  constructor
  · intro h
    by_contra ne
    have e : exclude S (restrict S x) ∈ localCNF S table a :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ne⟩)
    exact (satisfies_exclude S _ x).mp (h _ e) rfl
  · intro h c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
    apply (satisfies_exclude S b x).mpr
    intro e
    exact (mem_filter.mp hb).2 (e ▸ h)

theorem localCNF_size (S : Finset (Fin n)) (table : (S → Bool) → ZMod q)
    (a : ZMod q) :
    (localCNF S table a).card ≤ 2^S.card ∧
    ∀ c ∈ localCNF S table a, c.card ≤ S.card := by
  constructor
  · unfold localCNF
    apply le_trans card_image_le
    exact le_trans (card_filter_le _ _) (by simp)
  · intro c hc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hc
    exact le_trans card_image_le (by simp)


variable {r : ℕ}

def jointCNF (S : Fin r → Finset (Fin n)) (table : (i : Fin r) → (S i → Bool) → ZMod q)
    (residue : Fin r → ZMod q) : CNF n :=
  univ.biUnion fun i => localCNF (S i) (table i) (residue i)

theorem jointCNF_correct (S : Fin r → Finset (Fin n))
    (table : (i : Fin r) → (S i → Bool) → ZMod q) (residue : Fin r → ZMod q)
    (x : Assignment n) :
    satisfied x (jointCNF S table residue) ↔
      (fun i => table i (restrict (S i) x)) = residue := by
  constructor
  · intro h
    funext i
    apply (localCNF_correct _ _ _ _).mp
    exact fun c hc => h c (mem_biUnion.mpr ⟨i, mem_univ _, hc⟩)
  · intro h c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    exact (localCNF_correct _ _ _ _).mpr (congrFun h i) c hi

theorem jointCNF_wires (S : Fin r → Finset (Fin n))
    (table : (i : Fin r) → (S i → Bool) → ZMod q) (residue : Fin r → ZMod q)
    (B : ℕ) (small : ∀ i, (S i).card ≤ B) :
    wireCount (jointCNF S table residue) ≤ 1 + r * 2^B * (1+B) := by
  let F := jointCNF S table residue
  have count : F.card ≤ r * 2^B := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_card_nsmul _ _ (2^B) ?_)
    · simp
    · intro i _
      exact (localCNF_size _ _ _).1.trans (Nat.pow_le_pow_right (by decide) (small i))
  have width (c : Clause n) (hc : c ∈ F) : 1 + c.card ≤ 1+B := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    exact Nat.add_le_add_left (((localCNF_size _ _ _).2 c hi).trans (small i)) _
  apply Nat.add_le_add_left
  exact (sum_le_card_nsmul _ _ (1+B) width).trans
    (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right (1+B) count)

variable [NeZero q]

/-- A residue tuple contributes its multiplicity exactly when all its
local tests hold. No primality or invertibility assumption is needed. -/
theorem localProductResidue (S : Fin r → Finset (Fin n))
    (table : (i : Fin r) → (S i → Bool) → ZMod q) (sign : ZMod q)
    (x : Assignment n) :
    (∑ a : Fin r → ZMod q, if satisfied x (jointCNF S table a) then
      ((sign * ∏ i, a i).val : ZMod q) else 0) =
      sign * ∏ i, table i (restrict (S i) x) := by
  simp only [jointCNF_correct, ZMod.natCast_zmod_val]
  exact Fintype.sum_ite_eq _ (fun a : Fin r → ZMod q => sign * ∏ i, a i)

/-- The depth-three conversion with all wires counted, including all
copies of a CNF. An offset can be included as a constant product term. -/
theorem modOfLocalProducts {γ : Type} [Fintype γ]
    (S : γ → Fin r → Finset (Fin n))
    (table : (a : γ) → (i : Fin r) → (S a i → Bool) → ZMod q)
    (sign : γ → ZMod q) (B : ℕ) (small : ∀ a i, (S a i).card ≤ B) :
    hasModOfCNFs q (Fintype.card γ * q^r * (q * (1 + r * 2^B * (1+B))))
      (fun x => (∑ a, sign a * ∏ i, table a i (restrict (S a i) x)) = 0) := by
  let Index := γ × (Fin r → ZMod q)
  let gates (a : Index) := jointCNF (S a.1) (table a.1) a.2
  let copies (a : Index) := (sign a.1 * ∏ i, a.2 i).val
  refine ⟨Index, inferInstance, gates, copies, ?_, ?_⟩
  · apply le_trans (sum_le_card_nsmul _ _ (q * (1 + r * 2^B * (1+B))) ?_)
    · simp [Index, ZMod.card]
    · intro a _
      exact Nat.mul_le_mul (le_of_lt (ZMod.val_lt _))
        (jointCNF_wires _ _ _ B (small a.1))
  · intro x
    unfold gates copies
    rw [Fintype.sum_prod_type]
    simp only [localProductResidue]

end
end IntegralModelCounts
