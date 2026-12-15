import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The allowable exponents for projective avoidance

For the projective avoidance product of `avoidall13` we prove
the exact set of exponents making it nonnegative at *every* rank up to
a given bound, the obstruction in the first forbidden rank and the support
of the resulting products over simple types.

The second part proves the field-independent sharp bound for arbitrary
integer ranks satisfying the local submodularity law. It constructs the
law on subsets by inclusion and exclusion and proves both inverse formulas.
The example of distinct lines in a plane establishes necessity. These
arguments concern numerical ranks and do not assume a classification
of group schemes.

The final part proves the product identity itself for finite vector
spaces over division rings. It builds a system of line representatives
by adjoining translates of hyperplanes. This gives a direct proof of
the obstruction for the actual family of linear ranks. The passage to
group schemes and the construction using Dieudonné modules are outside
this file.
-/

namespace FieldLaw
open Finset
noncomputable section

/-- Avoidance of the lines in rank `r` at the parameter `x`. -/
def avoid (q x : ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ range r, (1 - q ^ j / x)

/-- Every subquotient rank through `m` has nonnegative avoidance mass. -/
def Admissible (q x : ℝ) (m : ℕ) : Prop :=
  ∀ r ≤ m, 0 ≤ avoid q x r

variable {q x t : ℝ} {r m b : ℕ}

/-- Strict positivity up to the last rank before a zero or a sign change. -/
theorem avoid_pos (hq : 1 < q) (hr : r ≤ ⌈t⌉₊) :
    0 < avoid q (q ^ t) r := by
  apply prod_pos
  intro j hj
  have hjt : (j : ℝ) < t := Nat.lt_ceil.mp ((mem_range.mp hj).trans_le hr)
  apply sub_pos.mpr
  rw [div_lt_one (Real.rpow_pos_of_pos (by linarith : 0 < q) t), ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hq hjt

/-- At a power of `q` the factor at index `b` forces all later products to vanish. -/
theorem avoid_zero (hq : 1 < q) (hr : b < r) :
    avoid q (q ^ b) r = 0 := by
  apply prod_eq_zero (mem_range.mpr hr)
  rw [div_self (pow_ne_zero b (by linarith : q ≠ 0)), sub_self]

/-- Between consecutive powers the first negative factor occurs in rank `b + 2`.
All smaller ranks have strictly positive mass. -/
theorem first_negative (hq : 1 < q) (hl : q ^ b < x) (hu : x < q ^ (b + 1)) :
    (∀ r < b + 2, 0 < avoid q x r) ∧ avoid q x (b + 2) < 0 := by
  have hx : 0 < x := (pow_pos (by linarith : 0 < q) b).trans hl
  have earlier : ∀ r < b + 2, 0 < avoid q x r := by
    intro r hr
    apply prod_pos
    intro j hj
    have hjr := mem_range.mp hj
    exact sub_pos.mpr ((div_lt_one hx).mpr
      ((pow_le_pow_right₀ hq.le (show j ≤ b by omega)).trans_lt hl))
  refine ⟨earlier, ?_⟩
  rw [avoid, prod_range_succ]
  exact mul_neg_of_pos_of_neg (earlier (b + 1) (by omega))
    (sub_neg.mpr ((one_lt_div hx).mpr hu))

/-- The sharp finite-rank criterion in the normalized exponent `t = s / b_D`.
The subtraction is over the reals, so the statement also covers rank zero. -/
theorem admissible_iff (hq : 1 < q) (ht : 0 < t) :
    Admissible q (q ^ t) m ↔ (∃ b : ℕ, t = b) ∨ (m : ℝ) - 1 ≤ t := by
  constructor
  · intro h
    by_cases he : t = (⌊t⌋₊ : ℝ)
    · exact Or.inl ⟨_, he⟩
    right
    have lo : (⌊t⌋₊ : ℝ) < t := lt_of_le_of_ne (Nat.floor_le ht.le) (Ne.symm he)
    have hl : q ^ ⌊t⌋₊ < q ^ t := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt hq lo
    have hu : q ^ t < q ^ (⌊t⌋₊ + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt hq (Nat.lt_succ_floor t)
    have hm : m < ⌊t⌋₊ + 2 :=
      lt_of_not_ge fun hle => (first_negative hq hl hu).2.not_ge (h _ hle)
    have hc : (m : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast (show m ≤ ⌊t⌋₊ + 1 by omega)
    linarith
  · rintro (⟨b, rfl⟩ | hc) r hr
    · by_cases h : r ≤ b
      · exact (avoid_pos hq (by simpa using h)).le
      · rw [Real.rpow_natCast, avoid_zero hq (lt_of_not_ge h)]
    · apply prod_nonneg
      intro j hj
      have hjm : (j : ℝ) + 1 ≤ m := by
        exact_mod_cast (show j + 1 ≤ m from (mem_range.mp hj).trans_le hr)
      apply sub_nonneg.mpr
      rw [div_le_one (Real.rpow_pos_of_pos (by linarith : 0 < q) t), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)

/-- The support at an admissible exponent stops at its ceiling. -/
theorem support_iff (hq : 1 < q) (ht : 0 < t) (h : Admissible q (q ^ t) m)
    (hr : r ≤ m) : 0 < avoid q (q ^ t) r ↔ r ≤ ⌈t⌉₊ := by
  refine ⟨fun hp => ?_, avoid_pos hq⟩
  by_contra! hlt
  have he : t = (⌈t⌉₊ : ℝ) := by
    rcases (admissible_iff hq ht).mp h with ⟨b, rfl⟩ | hc
    · rw [Nat.ceil_natCast]
    · have hle : (⌈t⌉₊ : ℝ) + 1 ≤ m := by
        exact_mod_cast (show ⌈t⌉₊ + 1 ≤ m from hlt.trans_le hr)
      exact le_antisymm (Nat.le_ceil t) (by linarith)
  have hx : q ^ t = q ^ ⌈t⌉₊ := by rw [← Real.rpow_natCast, ← he]
  rw [hx, avoid_zero hq hlt] at hp
  exact lt_irrefl _ hp

/-- Removing the rank bound leaves precisely positive integral exponents. -/
theorem all_ranks_iff (hq : 1 < q) (ht : 0 < t) :
    (∀ r, 0 ≤ avoid q (q ^ t) r) ↔ ∃ b : ℕ, 0 < b ∧ t = b := by
  constructor
  · intro h
    have ha : Admissible q (q ^ t) (⌈t⌉₊ + 2) := fun r _ => h r
    rcases (admissible_iff hq ht).mp ha with ⟨b, rfl⟩ | hc
    · exact ⟨b, by exact_mod_cast ht, rfl⟩
    · push_cast at hc
      linarith [Nat.le_ceil t]
  · rintro ⟨b, _, hb⟩ r
    exact (admissible_iff hq ht).mpr (Or.inl ⟨b, hb⟩) r le_rfl

/-- In the original units, the unrestricted test recovers the multiples
of the extension degree `a` from the field order `p ^ a`. -/
theorem multiples_iff {p a s : ℝ} (hp : 1 < p) (ha : 0 < a) (hs : 0 < s) :
    (∀ r, 0 ≤ avoid (p ^ a) (p ^ s) r) ↔ ∃ b : ℕ, 0 < b ∧ s = b * a := by
  have hx : (p ^ a) ^ (s / a) = p ^ s := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ p), mul_div_cancel₀ _ ha.ne']
  rw [← hx, all_ranks_iff (Real.one_lt_rpow hp ha) (div_pos hs ha)]
  simp_rw [div_eq_iff ha.ne']

/-- The bounded-order version. The degrees b of the simple types satisfy
`a = j * b` for a positive integer j. The extremal choice b = a, m = n
already imposes the whole restriction. -/
theorem bounded_order_iff {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    (∀ (Q b : ℝ), 1 < Q → 0 < b → (∃ j : ℕ, 0 < j ∧ a = j * b) →
      ∀ m ≤ n, Admissible Q (Q ^ (s / b)) m) ↔
    (∃ k : ℕ, 0 < k ∧ s = k * a) ∨ a * ((n : ℝ) - 1) ≤ s := by
  constructor
  · intro h
    have test := h 2 a one_lt_two ha ⟨1, by decide, by simp⟩ n le_rfl
    rcases (admissible_iff one_lt_two (div_pos hs ha)).mp test with ⟨k, he⟩ | ht
    · have hk := div_pos hs ha
      rw [he] at hk
      exact Or.inl ⟨k, by exact_mod_cast hk, (div_eq_iff ha.ne').mp he⟩
    · exact Or.inr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp ht)
  · rintro h Q b hq hb ⟨j, hj, he⟩ m hm
    apply (admissible_iff hq (div_pos hs hb)).mpr
    rcases h with ⟨k, _, hk⟩ | ht
    · left
      refine ⟨k * j, (div_eq_iff hb.ne').mpr ?_⟩
      rw [hk, he, Nat.cast_mul, mul_assoc]
    · right
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
      have hba : b ≤ a := by rw [he]; exact le_mul_of_one_le_left hb.le hj'
      have hma : (m : ℝ) ≤ n := by exact_mod_cast hm
      have ht' : (n : ℝ) - 1 ≤ s / a :=
        (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact ht)
      exact (sub_le_sub_right hma 1).trans
        (ht'.trans (div_le_div_of_nonneg_left hs.le hb hba))

section Types

variable {D : Type*} [Fintype D] {Q T : D → ℝ} {M R : D → ℕ} {w : ℝ}

/-- The numerical part of `localsocle13`. At a subgroup H, `w` is its
containment probability and `R` is the vector of socle multiplicities
in the quotient. The normalized exponents are `T i = s / b i`. -/
def mass (w : ℝ) (Q T : D → ℝ) (R : D → ℕ) : ℝ :=
  w * ∏ i, avoid (Q i) (Q i ^ T i) (R i)

/-- The separate rank tests are necessary and sufficient for nonnegativity
on the full box of multiplicities. Necessity uses vectors supported on
one type. -/
theorem mass_nonneg_iff (hw : 0 < w) (hQ : ∀ i, 1 < Q i) (hT : ∀ i, 0 < T i) :
    (∀ R ≤ M, 0 ≤ mass w Q T R) ↔
      ∀ i, (∃ b : ℕ, T i = b) ∨ (M i : ℝ) - 1 ≤ T i := by
  classical
  constructor
  · intro h i
    apply (admissible_iff (hQ i) (hT i)).mp
    intro r hr
    let v : D → ℕ := fun j => if j = i then r else 0
    have hv : v ≤ M := by
      intro j
      by_cases he : j = i <;> simp [v, he, hr]
    have h' := h v hv
    rw [mass, prod_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => by simp [v, hj, avoid]), show v i = r by simp [v]] at h'
    exact nonneg_of_mul_nonneg_right h' hw
  · intro h R hR
    exact mul_nonneg hw.le (prod_nonneg fun i _ =>
      (admissible_iff (hQ i) (hT i)).mpr (h i) (R i) (hR i))

/-- Positive mass requires and suffices that each quotient multiplicity
is at most the ceiling of its normalized exponent. -/
theorem mass_support_iff (hw : 0 < w) (hQ : ∀ i, 1 < Q i) (hT : ∀ i, 0 < T i)
    (ha : ∀ i, (∃ b : ℕ, T i = b) ∨ (M i : ℝ) - 1 ≤ T i) (hr : R ≤ M) :
    0 < mass w Q T R ↔ ∀ i, R i ≤ ⌈T i⌉₊ := by
  have h i := (admissible_iff (hQ i) (hT i)).mpr (ha i)
  rw [mass, mul_pos_iff_of_pos_left hw]
  constructor
  · intro hp i
    apply (support_iff (hQ i) (hT i) (h i) (hr i)).mp
    have hn := prod_ne_zero_iff.mp hp.ne' i (mem_univ i)
    exact lt_of_le_of_ne (h i _ (hr i)) hn.symm
  · intro hR
    exact prod_pos fun i _ => avoid_pos (hQ i) (hR i)

end Types

section FiniteLaws
variable {I : Type*} [DecidableEq I]

/-- Inclusion and exclusion for success throughout `A` and failure throughout `B`. -/
def atom (w : Finset I → ℝ) (A B : Finset I) : ℝ :=
  ∑ J ∈ B.powerset, (-1 : ℝ) ^ J.card * w (A ∪ J)

variable {w : Finset I → ℝ} {A B : Finset I} {i : I} {x : ℝ}

@[simp] theorem atom_empty (w : Finset I → ℝ) (A : Finset I) : atom w A ∅ = w A := by
  simp [atom]

theorem atom_split (w : Finset I → ℝ) (A : Finset I) (hi : i ∉ B) :
    atom w A (insert i B) + atom w (insert i A) B = atom w A B := by
  simp only [atom, sum_powerset_insert hi, add_assoc]
  suffices (∑ J ∈ B.powerset, (-1 : ℝ) ^ (insert i J).card * w (A ∪ insert i J)) +
      (∑ J ∈ B.powerset, (-1 : ℝ) ^ J.card * w (insert i A ∪ J)) = 0 by
    rw [this, add_zero]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro J hJ
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hJ) hi),
    union_insert, insert_union, pow_succ, mul_neg_one, neg_mul, neg_add_cancel]

theorem atom_singleton (w : Finset I → ℝ) (A : Finset I) (i : I) :
    atom w A {i} = w A - w (insert i A) := by
  exact eq_sub_of_add_eq (by simpa using atom_split w A (notMem_empty i))

/-- Summing over all exact patterns on a set of free indices recovers
the prescribed intersection. -/
theorem recover (w : Finset I → ℝ) (A B : Finset I) :
    ∑ J ∈ B.powerset, atom w (A ∪ J) (B \ J) = w A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih]
    apply sum_congr rfl
    intro J hJ
    rw [insert_sdiff_of_notMem B (notMem_mono (mem_powerset.mp hJ) hi),
      insert_sdiff_insert, sdiff_insert_of_notMem hi, union_insert]
    exact atom_split w _ (fun h => hi (mem_sdiff.mp h).1)

section
variable [Fintype I]

/-- Mass assigned to the exact set of successes. -/
def exactMass (w : Finset I → ℝ) (S : Finset I) : ℝ := atom w S (univ \ S)

/-- Boolean moments of a law on the sets of successes. -/
def moments (c : Finset I → ℝ) (A : Finset I) : ℝ := ∑ S with A ⊆ S, c S

theorem moments_exactMass (w : Finset I → ℝ) (A : Finset I) :
    moments (exactMass w) A = w A := by
  rw [moments, ← recover w A (univ \ A)]
  apply sum_bij' (fun S _ => S \ A) (fun J _ => A ∪ J)
  · intro S _
    simp only [mem_powerset]
    exact fun j hj => mem_sdiff.mpr ⟨mem_univ j, (mem_sdiff.mp hj).2⟩
  · intro J _
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2
  · intro J hJ
    have hj : ∀ j ∈ J, j ∉ A := fun j h => (mem_sdiff.mp (mem_powerset.mp hJ h)).2
    ext j
    simp only [mem_sdiff, mem_union]
    specialize hj j
    tauto
  · intro S hS
    rw [union_sdiff_of_subset (mem_filter.mp hS).2, exactMass]
    have he : (univ \ A) \ (S \ A) = univ \ S := by
      ext j
      have hj : j ∈ A → j ∈ S := fun h => (mem_filter.mp hS).2 h
      simp only [mem_sdiff, mem_univ]
      tauto
    rw [he]

theorem atom_moments (c : Finset I → ℝ) (A B : Finset I) :
    atom (moments c) A B = ∑ S with A ⊆ S ∧ Disjoint B S, c S := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp [moments]
  | @insert i B hi ih =>
    rw [eq_sub_of_add_eq (atom_split (moments c) A hi), ih, ih]
    simp only [sum_filter, ← sum_sub_distrib, insert_subset_iff, disjoint_insert_left]
    apply sum_congr rfl
    intro S _
    by_cases h : i ∈ S <;> simp [h]

/-- Any joint law is forced on the exact patterns. -/
theorem exactMass_moments (c : Finset I → ℝ) (S : Finset I) :
    exactMass (moments c) S = c S := by
  rw [exactMass, atom_moments]
  apply sum_eq_single_of_mem S (mem_filter.mpr ⟨mem_univ S, Subset.rfl,
    disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)⟩)
  intro T hT hne
  obtain ⟨hst, hd⟩ := (mem_filter.mp hT).2
  exfalso
  apply hne
  apply Subset.antisymm _ hst
  intro i hi
  by_contra h
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ i, h⟩) hi

end

/-- The two bounds on the conditional intersections. In the subgroup
application, `step` follows from the order of a nontrivial image being
at least p. The order of a sum is at most the product of the orders
of the summands, which gives `pair` after passing to the quotient. -/
structure Bounds (x : ℝ) (w : Finset I → ℝ) : Prop where
  pos : ∀ A, 0 < w A
  step : ∀ A i, w (insert i A) = w A ∨ x * w (insert i A) ≤ w A
  pair : ∀ A i j, w (insert i A) * w (insert j A) ≤ w A * w (insert i (insert j A))

theorem Bounds.decreases (h : Bounds x w) (hx : 1 < x) (A : Finset I) (i : I) :
    w (insert i A) ≤ w A := by
  rcases h.step A i with he | hc
  · exact he.le
  · exact (le_mul_of_one_le_left (h.pos _).le hx.le).trans hc

/-- If one index leaves the weight unchanged, choose it first. Otherwise
each step multiplies the weight by at most `1/x`, and any first index works. -/
private theorem choose_first (h : Bounds x w) (hx : 1 < x) (A : Finset I)
    (hne : B.Nonempty) :
    ∃ i ∈ B, ∀ j ∈ B, w (insert j A) - w (insert i (insert j A)) ≤
      (w A - w (insert i A)) / x := by
  have hx' : 0 < x := by linarith
  by_cases he : ∃ i ∈ B, w (insert i A) = w A
  · obtain ⟨i, hi, eq⟩ := he
    refine ⟨i, hi, fun j _ => ?_⟩
    have hp := h.pair A i j
    rw [eq] at hp
    rw [eq, sub_self, zero_div]
    exact sub_nonpos.mpr (le_of_mul_le_mul_left hp (h.pos A))
  · obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, fun j hj => ?_⟩
    have hstep := (h.step A j).resolve_left (fun eq => he ⟨j, hj, eq⟩)
    apply (le_div_iff₀ hx').mpr
    apply le_of_mul_le_mul_left _ (h.pos A)
    have h1 := mul_le_mul_of_nonneg_left (h.pair A i j) hx'.le
    have h2 := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr (h.decreases hx A i))
    linarith only [h1, h2]

/-- Extra failures only decrease an atom when all smaller slices are
nonnegative. -/
private theorem atom_le_one_failure {n : ℕ}
    (lower : ∀ A C, (C : Finset I).card < n → 0 ≤ atom w A C)
    (hi : i ∉ B) (hn : B.card < n) :
    atom w A (insert i B) ≤ w A - w (insert i A) := by
  induction B using Finset.induction_on with
  | empty => exact (atom_singleton w A i).le
  | @insert j C hj ih =>
    rw [card_insert_of_notMem hj] at hn
    obtain ⟨hne, hi⟩ : i ≠ j ∧ i ∉ C := by simpa using hi
    have hji : j ∉ insert i C := by simp [Ne.symm hne, hj]
    rw [insert_comm, eq_sub_of_add_eq (atom_split w A hji)]
    exact (sub_le_self _ (lower _ _ (by rw [card_insert_of_notMem hi]; exact hn))).trans
      (ih hi (by omega))

/-- Subtract the cost of each additional failure from the first failure.
The proof applies to signed masses because it only uses positivity
in strictly smaller families. -/
private theorem atom_lower {n : ℕ} {c : ℝ}
    (lower : ∀ A C, (C : Finset I).card < n → 0 ≤ atom w A C)
    (hi : i ∉ B) (hn : B.card < n)
    (cost : ∀ j ∈ B, w (insert j A) - w (insert i (insert j A)) ≤ c) :
    w A - w (insert i A) - B.card * c ≤ atom w A (insert i B) := by
  induction B using Finset.induction_on with
  | empty => simp [atom_singleton]
  | @insert j C hj ih =>
    rw [card_insert_of_notMem hj] at hn
    obtain ⟨hne, hi⟩ : i ≠ j ∧ i ∉ C := by simpa using hi
    have hji : j ∉ insert i C := by simp [Ne.symm hne, hj]
    have hu := (atom_le_one_failure (A := insert j A) lower hi
      (by omega)).trans (cost j (mem_insert_self _ _))
    have hl := ih hi (by omega) (fun k hk => cost k (mem_insert_of_mem hk))
    rw [insert_comm, eq_sub_of_add_eq (atom_split w A hji),
      card_insert_of_notMem hj, Nat.cast_succ]
    linarith

/-- At most `x + 1` tests give nonnegative atoms, uniformly in the family. -/
theorem atom_nonneg (h : Bounds x w) (hx : 1 < x) (A B : Finset I)
    (hB : (B.card : ℝ) ≤ x + 1) : 0 ≤ atom w A B := by
  induction hn : B.card using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have lower : ∀ A C, (C : Finset I).card < n → 0 ≤ atom w A C := by
      intro A C hc
      have hc' : (C.card : ℝ) < B.card := by exact_mod_cast (hc.trans_eq hn.symm)
      exact ih C.card hc A C (hc'.le.trans hB) rfl
    rcases B.eq_empty_or_nonempty with rfl | hne
    · rw [atom_empty]
      exact (h.pos _).le
    obtain ⟨i, hi, hc⟩ := choose_first h hx A hne
    have lt := card_erase_lt_of_mem hi
    have hl := atom_lower (B := B.erase i) lower (notMem_erase i B) (by omega)
      (fun j hj => hc j (mem_of_mem_erase hj))
    rw [insert_erase hi] at hl
    have hsize : ((B.erase i).card : ℝ) ≤ x := by
      have hh : ((B.erase i).card : ℝ) + 1 ≤ B.card := by
        exact_mod_cast (show (B.erase i).card + 1 ≤ B.card from lt)
      linarith
    have hx' : 0 < x := by linarith
    have hu := mul_le_mul_of_nonneg_right hsize
      (div_nonneg (sub_nonneg.mpr (h.decreases hx A i)) hx'.le)
    rw [mul_div_cancel₀ _ hx'.ne'] at hu
    exact (sub_nonneg.mpr hu).trans hl

/-- Integer-valued ranks with the local diminishing-returns inequality.
They include logarithms to base p of the orders of sums of subgroups. -/
structure Rank (d : Finset I → ℕ) : Prop where
  zero : d ∅ = 0
  mono : ∀ A i, d A ≤ d (insert i A)
  submod : ∀ A i j, d A + d (insert i (insert j A)) ≤ d (insert i A) + d (insert j A)

def weights (x : ℝ) (d : Finset I → ℕ) (A : Finset I) : ℝ := (x ^ d A)⁻¹

theorem Rank.bounds {d : Finset I → ℕ} (hd : Rank d) (hx : 1 < x) :
    Bounds x (weights x d) := by
  have hx' : 0 < x := by linarith
  constructor
  · exact fun _ => inv_pos.mpr (pow_pos hx' _)
  · intro A i
    rcases Nat.lt_or_eq_of_le (hd.mono A i) with h | h
    · right
      rw [weights, weights, mul_inv_le_iff₀ (pow_pos hx' _), inv_mul_eq_div,
        le_div_iff₀ (pow_pos hx' _), mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ hx.le h
    · left
      simp [weights, h]
  · intro A i j
    simp only [weights, ← mul_inv, ← pow_add]
    exact (inv_le_inv₀ (pow_pos hx' _) (pow_pos hx' _)).mpr
      (pow_le_pow_right₀ hx.le (hd.submod A i j))

/-- The rank of distinct lines in a plane, including the empty subset. -/
def plane (A : Finset I) : ℕ := min 2 A.card

theorem plane_rank (I : Type*) [DecidableEq I] : Rank (plane (I := I)) := by
  constructor
  · simp [plane]
  · intro A i
    exact min_le_min_left _ (card_le_card (subset_insert i A))
  · intro A i j
    unfold plane
    by_cases hi : i ∈ A
    · rw [insert_eq_of_mem hi, insert_eq_of_mem (mem_insert_of_mem hi)]
    by_cases hj : j ∈ A
    · rw [insert_eq_of_mem hj, add_comm]
    have hc := card_insert_le i (insert j A)
    rw [card_insert_of_notMem hj] at hc
    rw [card_insert_of_notMem hj, card_insert_of_notMem hi]
    omega

private theorem plane_constant (x : ℝ) (hA : 2 ≤ A.card) (B : Finset I) :
    atom (weights x plane) A B = ∑ J ∈ B.powerset, (-1 : ℝ) ^ J.card * (x ^ 2)⁻¹ := by
  apply sum_congr rfl
  intro J _
  have h : 2 ≤ (A ∪ J).card := hA.trans (card_le_card subset_union_left)
  rw [weights, plane, min_eq_left h]

private theorem plane_vanish (x : ℝ) (hA : 2 ≤ A.card) (hB : B.Nonempty) :
    atom (weights x plane) A B = 0 := by
  obtain ⟨i, hi⟩ := hB
  have h := atom_split (weights x plane) A (notMem_erase i B)
  rw [insert_erase hi, plane_constant x hA (B.erase i),
    plane_constant x (hA.trans (card_le_card (subset_insert i A))) (B.erase i)] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Exactly one specified line succeeds. -/
private theorem plane_one (x : ℝ) (hi : i ∉ B) (hB : B.Nonempty) :
    atom (weights x plane) {i} B = 1 / x - 1 / x ^ 2 := by
  induction B using Finset.induction_on with
  | empty => simp at hB
  | @insert j B hj ih =>
    obtain ⟨hne, hi⟩ : i ≠ j ∧ i ∉ B := by simpa using hi
    have hcard : (insert j ({i} : Finset I)).card = 2 := by
      simp [Ne.symm hne]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [Finset.insert_empty, atom_singleton]
      simp [weights, plane, hcard]
    · rw [eq_sub_of_add_eq (atom_split _ _ hj), ih hi hB,
        plane_vanish _ hcard.ge hB, sub_zero]

/-- The union calculation for distinct lines in a plane by Boolean inversion. -/
theorem plane_empty_mass (x : ℝ) (hB : B.Nonempty) :
    atom (weights x plane) ∅ B = 1 - (B.card / x - (B.card - 1) / x ^ 2) := by
  induction B using Finset.induction_on with
  | empty => simp at hB
  | @insert i B hi ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [Finset.insert_empty, atom_singleton]
      simp [weights, plane]
    · rw [eq_sub_of_add_eq (atom_split _ _ hi), ih hB, Finset.insert_empty, plane_one _ hi hB,
        card_insert_of_notMem hi, Nat.cast_succ]
      ring

variable [Fintype I]

/-- An ordinary finite probability law on the exact sets of successes. -/
def Realizable (w : Finset I → ℝ) : Prop :=
  ∃ c : Finset I → ℝ, (∀ S, 0 ≤ c S) ∧ (∑ S, c S) = 1 ∧ moments c = w

theorem realizable_iff (hw : w ∅ = 1) :
    Realizable w ↔ ∀ S, 0 ≤ exactMass w S := by
  constructor
  · rintro ⟨c, hc, _, rfl⟩ S
    rw [exactMass_moments]
    exact hc S
  · intro h
    refine ⟨exactMass w, h, ?_, funext (moments_exactMass w)⟩
    simpa [moments] using (moments_exactMass w ∅).trans hw

theorem realizable_of_card_le (h : Bounds x w) (hw : w ∅ = 1) (hx : 1 < x)
    (hI : (Fintype.card I : ℝ) ≤ x + 1) : Realizable w := by
  apply (realizable_iff hw).mpr
  intro S
  exact atom_nonneg h hx S _ ((Nat.cast_le.mpr (card_le_univ _)).trans hI)

/-- For `N` distinct lines of a plane, the forced mass of the union
exceeds one exactly in the forbidden range. -/
theorem plane_obstruction {N : ℝ} (hx : 1 < x) :
    1 < N / x - (N - 1) / x ^ 2 ↔ x < N - 1 := by
  have hx' : 0 < x := by linarith
  have hid : N / x - (N - 1) / x ^ 2 - 1 = (x - 1) * (N - 1 - x) / x ^ 2 := by
    field_simp
    ring
  rw [← sub_pos, hid, div_pos_iff_of_pos_right (sq_pos_of_pos hx'),
    mul_pos_iff_of_pos_left (sub_pos.mpr hx), sub_pos]

/-- The rank-two example exactly attains the cutoff. -/
theorem plane_iff (I : Type*) [DecidableEq I] [Fintype I] (hx : 1 < x) :
    Realizable (weights x (plane (I := I))) ↔ (Fintype.card I : ℝ) ≤ x + 1 := by
  have h0 : weights x (plane (I := I)) ∅ = 1 := by simp [weights, plane]
  constructor
  · intro h
    by_contra! hgt
    have hN : 0 < Fintype.card I := by exact_mod_cast (show 0 < (Fintype.card I : ℝ) by linarith)
    have hB : (univ : Finset I).Nonempty := card_pos.mp (by simpa using hN)
    have hp := (realizable_iff h0).mp h ∅
    rw [exactMass, sdiff_empty, plane_empty_mass x hB, card_univ] at hp
    exact (plane_obstruction (N := Fintype.card I) hx).mpr (by linarith)
      |>.not_ge (sub_nonneg.mp hp)
  · exact realizable_of_card_le ((plane_rank I).bounds hx) h0 hx

/-- The sharp uniform family-size theorem for integer submodular ranks.
The sole witness needed for necessity is the rank of distinct lines
in a plane. This includes the empty index type. -/
theorem uniform_iff (I : Type*) [DecidableEq I] [Fintype I] (hx : 1 < x) :
    (∀ d : Finset I → ℕ, Rank d → Realizable (weights x d)) ↔
      (Fintype.card I : ℝ) ≤ x + 1 := by
  constructor
  · intro h
    exact (plane_iff I hx).mp (h plane (plane_rank I))
  · intro hI d hd
    exact realizable_of_card_le (hd.bounds hx) (by simp [weights, hd.zero]) hx hI

end FiniteLaws

section Projective

variable {I : Type*} [DecidableEq I] {d : Finset I → ℕ} {B C : Finset I} {i : I}

/-- One step in a flag of projective spaces. A new line raises the rank
of every subset of the old hyperplane by one. Two different new lines
span an old line. The latter property is written as a rank equality
that persists after adjoining any further indices. -/
structure Layer (d : Finset I → ℕ) (B C : Finset I) : Prop where
  disjoint : Disjoint B C
  raises : ∀ i ∈ C, ∀ J ⊆ B, d (insert i J) = d J + 1
  meets : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ k ∈ B, ∀ J,
    d (insert k (insert j (insert i J))) = d (insert j (insert i J))

/-- Two successes forcing an old line cannot occur when all old lines
are avoided. This cancellation holds even for signed masses. -/
private theorem forced_zero {j : I} (x : ℝ)
    (h : ∃ k ∈ B, ∀ J, d (insert k (insert j (insert i J))) = d (insert j (insert i J))) :
    atom (weights x d) {j, i} (B ∪ C) = 0 := by
  obtain ⟨k, hk, he⟩ := h
  have hk' : k ∈ B ∪ C := mem_union_left _ hk
  have hs := atom_split (weights x d) {j, i} (notMem_erase k (B ∪ C))
  rw [insert_erase hk'] at hs
  rw [eq_sub_of_add_eq hs]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro J _
  simp only [weights, insert_union, singleton_union, he]

private theorem old_failures (x : ℝ) (hi : i ∉ C) (hd : Disjoint B C)
    (h : ∀ j ∈ C, ∃ k ∈ B, ∀ J,
      d (insert k (insert j (insert i J))) = d (insert j (insert i J))) :
    atom (weights x d) {i} (B ∪ C) = atom (weights x d) {i} B := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert j C hj ih =>
    obtain ⟨hb, hd⟩ := disjoint_insert_right.mp hd
    have hj' : j ∉ B ∪ C := by simp [hb, hj]
    rw [union_insert, eq_sub_of_add_eq (atom_split _ _ hj'),
      forced_zero x (h j (mem_insert_self _ _)), sub_zero]
    exact ih (fun h => hi (mem_insert_of_mem h)) hd (fun k hk => h k (mem_insert_of_mem hk))

private theorem one_new_line (x : ℝ) (h : ∀ J ⊆ B, d (insert i J) = d J + 1) :
    atom (weights x d) {i} B = atom (weights x d) ∅ B / x := by
  rw [atom, atom, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro J hJ
  rw [empty_union, singleton_union, weights, weights, h J (mem_powerset.mp hJ),
    pow_succ, mul_inv, ← mul_assoc]

/-- One layer multiplies the mass of no successes by a linear factor. -/
theorem Layer.factor (h : Layer d B C) (x : ℝ) :
    atom (weights x d) ∅ (B ∪ C) = atom (weights x d) ∅ B * (1 - C.card / x) := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    obtain ⟨hb, hd⟩ := disjoint_insert_right.mp h.disjoint
    have hi' : i ∉ B ∪ C := by simp [hb, hi]
    have hs : Layer d B C :=
      ⟨hd, fun j hj => h.raises j (mem_insert_of_mem hj), fun j hj k hk =>
        h.meets j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)⟩
    have hp := h.meets i (mem_insert_self _ _)
    rw [union_insert, eq_sub_of_add_eq (atom_split _ _ hi'), Finset.insert_empty,
      old_failures x hi hd (fun j hj => hp j (mem_insert_of_mem hj) (by
        intro he
        exact hi (he.symm ▸ hj))),
      one_new_line x (h.raises i (mem_insert_self _ _)), ih hs,
      card_insert_of_notMem hi, Nat.cast_succ]
    ring

/-- A flag of length `r`, with `q ^ j` new lines in each step j. -/
structure Flag (q : ℝ) (r : ℕ) (d : Finset I → ℕ) (F : ℕ → Finset I) : Prop where
  start : F 0 = ∅
  zero : d ∅ = 0
  step : ∀ j < r, ∃ C, F (j + 1) = F j ∪ C ∧ (C.card : ℝ) = q ^ j ∧ Layer d (F j) C

/-- The projective product formula at every real parameter, by adding
the layers of the flag. No interpolation is required. -/
theorem Flag.avoidance {F : ℕ → Finset I} (h : Flag q r d F) (x : ℝ) :
    atom (weights x d) ∅ (F r) = avoid q x r := by
  induction r with
  | zero => simp [h.start, weights, h.zero, avoid]
  | succ r ih =>
    obtain ⟨C, he, hc, hl⟩ := h.step r (Nat.lt_succ_self r)
    have h' : Flag q r d F :=
      ⟨h.start, h.zero, fun j hj => h.step j (hj.trans (Nat.lt_succ_self r))⟩
    rw [he, hl.factor, hc, ih h']
    simp only [avoid, prod_range_succ]

/-- If every line has the prescribed joint moments, every initial
projective mass in a flag must be nonnegative. -/
theorem Flag.necessary [Fintype I] {F : ℕ → Finset I} (h : Flag q r d F)
    (hlaw : Realizable (weights x d)) : Admissible q x r := by
  obtain ⟨c, hc, _, he⟩ := hlaw
  intro k hk
  have h' : Flag q k d F := ⟨h.start, h.zero, fun j hj => h.step j (hj.trans_le hk)⟩
  rw [← h'.avoidance x, ← he, atom_moments]
  exact sum_nonneg (fun S _ => hc S)

end Projective


section VectorSpaces

open Module Submodule

variable (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Ordinary linear rank of a set of vectors. -/
def linearRank (S : Finset V) : ℕ := finrank K (span K (S : Set V))

variable {K} [DecidableEq V]

private theorem rank_insert {B : Finset V} {v : V} (hv : v ∉ span K (B : Set V)) :
    linearRank K (insert v B) = linearRank K B + 1 := by
  have hn : v ≠ 0 := fun he => hv (he.symm ▸ (span K (B : Set V)).zero_mem)
  have hd := (disjoint_span_singleton_of_notMem hv).symm
  have hh := (span K {v}).finrank_sup_add_finrank_inf_eq (span K (B : Set V))
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hn, add_comm 1] at hh
  rw [linearRank, coe_insert, span_insert]
  exact hh

/-- The set omits zero and meets every line of its span. -/
def Represents (K : Type*) [DivisionRing K] [Module K V] (B : Finset V) : Prop :=
  0 ∉ B ∧ ∀ y ∈ span K (B : Set V), y ≠ 0 → ∃ a : K, a • y ∈ B

variable [Fintype K] [Fintype V]

/-- Extend line representatives in a hyperplane H by its translate v + H.
The translate contains exactly one vector on each new line. -/
private theorem extend {B : Finset V} (hb : Represents K B) {v : V}
    (hv : v ∉ span K (B : Set V)) :
    ∃ C : Finset V, C.card = Fintype.card K ^ linearRank K B ∧
      Layer (linearRank K) B C ∧ Represents K (B ∪ C) ∧
      linearRank K (B ∪ C) = linearRank K B + 1 := by
  classical
  let H := span K (B : Set V)
  letI := Fintype.ofFinite H
  let C : Finset V := univ.image (fun y : H => v + y.val)
  have hmem (i : V) : i ∈ C ↔ ∃ y ∈ H, v + y = i := by
    simp [C]
  have out (i : V) (hi : i ∈ C) : i ∉ H := by
    obtain ⟨y, hy, rfl⟩ := (hmem i).mp hi
    intro h
    exact hv (by simpa using H.sub_mem h hy)
  have he : span K ((B ∪ C : Finset V) : Set V) = span K (insert v (B : Set V)) := by
    apply le_antisymm
    · apply span_le.mpr
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact subset_span (Set.mem_insert_of_mem _ h)
      · obtain ⟨y, hy, rfl⟩ := (hmem z).mp h
        exact mem_span_insert.mpr ⟨1, y, hy, by simp⟩
    · apply span_mono
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact mem_union_right _ ((hmem _).mpr ⟨0, H.zero_mem, add_zero _⟩)
      · exact mem_union_left _ h
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun y : H => v + y.val) :=
      fun _ _ h => Subtype.ext (add_left_cancel h)
    unfold C
    rw [card_image_of_injective _ hinj, card_univ,
      Module.card_eq_pow_finrank (K := K)]
    rfl
  · constructor
    · exact disjoint_left.mpr fun i hi hj => out i hj (subset_span hi)
    · intro i hi J hJ
      exact rank_insert (fun h => out i hi (span_mono (show (J : Set V) ⊆ B from hJ) h))
    · intro i hi j hj hne
      have hdiff : i - j ∈ H := by
        obtain ⟨y, hy, rfl⟩ := (hmem i).mp hi
        obtain ⟨z, hz, rfl⟩ := (hmem j).mp hj
        simpa using H.sub_mem hy hz
      obtain ⟨a, ha⟩ := hb.2 (i - j) hdiff (sub_ne_zero.mpr hne)
      refine ⟨a • (i - j), ha, fun J => ?_⟩
      let W := span K (insert j (insert i (J : Set V)))
      have hi' : i ∈ W := subset_span (by simp)
      have hj' : j ∈ W := subset_span (by simp)
      have hh := W.smul_mem a (W.sub_mem hi' hj')
      rw [linearRank, linearRank, Finset.coe_insert, Finset.coe_insert,
        Finset.coe_insert, span_insert_eq_span hh]
  · constructor
    · intro h0
      rcases mem_union.mp h0 with h | h
      · exact hb.1 h
      · exact out _ h H.zero_mem
    intro y hy hn
    rw [he, mem_span_insert] at hy
    obtain ⟨a, z, hz, rfl⟩ := hy
    by_cases ha : a = 0
    · subst a
      simp only [zero_smul, zero_add] at hn ⊢
      obtain ⟨b, hb'⟩ := hb.2 z hz hn
      exact ⟨b, mem_union_left _ hb'⟩
    · refine ⟨a⁻¹, mem_union_right _ ((hmem _).mpr ⟨a⁻¹ • z, H.smul_mem _ hz, ?_⟩)⟩
      rw [smul_add, inv_smul_smul₀ ha]
  · rw [linearRank, he, ← coe_insert]
    exact rank_insert hv

/-- In any finite vector space of dimension at least r there is a set
of vectors of rank r with the projective avoidance polynomial. Success
of proportional nonzero vectors represents the same line. -/
theorem projective (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype K] [Fintype V] [DecidableEq V] {r : ℕ} (hr : r ≤ finrank K V) :
    ∃ B : Finset V, linearRank K B = r ∧ Represents K B ∧
      ∀ x : ℝ, atom (weights x (linearRank K)) ∅ B = avoid (Fintype.card K) x r := by
  induction r with
  | zero =>
    refine ⟨∅, by simp [linearRank], ?_, ?_⟩
    · simp [Represents]
    · have h0 : linearRank K (∅ : Finset V) = 0 := by simp [linearRank]
      intro x
      rw [atom_empty, weights, h0]
      simp [avoid]
  | succ r ih =>
    obtain ⟨B, hB, hb, ha⟩ := ih (by omega)
    have hlt : finrank K (span K (B : Set V)) < finrank K V := by
      change linearRank K B < finrank K V
      rw [hB]
      exact hr
    obtain ⟨v, hv⟩ := (span K (B : Set V)).exists_of_finrank_lt hlt
    have hv' : v ∉ span K (B : Set V) := by simpa using hv 1 one_ne_zero
    obtain ⟨C, hc, hl, hrep, he⟩ := extend hb hv'
    refine ⟨B ∪ C, he.trans (congrArg (· + 1) hB), hrep, fun x => ?_⟩
    rw [hl.factor, ha, hc, hB, Nat.cast_pow]
    simp only [avoid, prod_range_succ]

/-- The joint law for all vectors forces the rank test at every
subspace dimension, hence the sharp restriction on the exponent. -/
theorem linear_necessary (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype K] [Fintype V] [DecidableEq V]
    (hlaw : Realizable (weights x (linearRank K (V := V)))) :
    Admissible (Fintype.card K) x (finrank K V) := by
  obtain ⟨c, hc, _, he⟩ := hlaw
  intro k hk
  obtain ⟨B, _, _, hB⟩ := projective K V hk
  rw [← hB x, ← he, atom_moments]
  exact sum_nonneg (fun S _ => hc S)

/-- The cutoff for the actual family indexed by vectors of a finite
vector space, written in the original exponent units. -/
theorem linear_cutoff (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype K] [Fintype V] [DecidableEq V] {p a s : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hs : 0 < s) (hq : (Fintype.card K : ℝ) = p ^ a)
    (hlaw : Realizable (weights (p ^ s) (linearRank K (V := V)))) :
    (∃ b : ℕ, 0 < b ∧ s = b * a) ∨ a * ((finrank K V : ℝ) - 1) ≤ s := by
  have h := linear_necessary K V hlaw
  have he : (p ^ a) ^ (s / a) = p ^ s := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ p), mul_div_cancel₀ _ ha.ne']
  rw [hq, ← he, admissible_iff (Real.one_lt_rpow hp ha) (div_pos hs ha)] at h
  rcases h with ⟨b, hb⟩ | h
  · have hpos := div_pos hs ha
    rw [hb] at hpos
    exact Or.inl ⟨b, by exact_mod_cast hpos, (div_eq_iff ha.ne').mp hb⟩
  · exact Or.inr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp h)

/-- Allowing all dimensions eliminates every nonintegral normalized
exponent. It is enough to test the vector spaces K^r. -/
theorem linear_multiples (K : Type*) [DivisionRing K] [Fintype K] [DecidableEq K]
    {p a s : ℝ} (hp : 1 < p) (ha : 0 < a) (hs : 0 < s)
    (hq : (Fintype.card K : ℝ) = p ^ a)
    (hlaw : ∀ r : ℕ, Realizable (weights (p ^ s) (linearRank K (V := Fin r → K)))) :
    ∃ b : ℕ, 0 < b ∧ s = b * a := by
  apply (multiples_iff hp ha hs).mp
  intro r
  have h := linear_necessary K (Fin r → K) (hlaw r)
  rw [hq, finrank_fin_fun] at h
  exact h r le_rfl

end VectorSpaces


end
end FieldLaw
