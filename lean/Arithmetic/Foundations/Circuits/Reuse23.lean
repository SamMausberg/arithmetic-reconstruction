import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-!
# Reused gates and changes to a table

The first part proves the adaptive inequality for every finite binary
tree of de Morgan questions on a cube. All costs count readings, so
complements are free. A formula for OR is obtained by de Morgan's law.

The second part treats two estimates used in the proof of the correction
radius. The first allows one independently chosen sign and translation
for each table. The second requires one choice of the mask for all groups.
-/

noncomputable section
namespace Reuse23
open Finset

section Entropy
open Real intervalIntegral MeasureTheory

private def reciprocal (p x : ℝ) := ((1-p)*x+p)⁻¹

private theorem continuousReciprocal {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    IntervalIntegrable (reciprocal p) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  unfold reciprocal
  refine ContinuousOn.inv₀ (by fun_prop) ?_
  intro x hx
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.1) hp).ne'

private lemma integralReciprocal {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∫ x in 0..1, reciprocal p x = (1-p)⁻¹ * log p⁻¹ := by
  unfold reciprocal
  rw [integral_comp_mul_add (fun x : ℝ => x⁻¹) (sub_ne_zero.mpr hp'.ne') p]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  rw [integral_inv_of_pos hp zero_lt_one, one_div]

private lemma add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a+b)/2)⁻¹ + ((a+b)/2)⁻¹ ≤ a⁻¹+b⁻¹ := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

/-- Binary entropy dominates four times the variance, also at the endpoints.
Divide by the variance and compare the two reciprocal integrals at their
midpoint. -/
theorem entropy_lower {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    4*p*(1-p) ≤ binEntropy p / log 2 := by
  obtain rfl | hp := eq_or_lt_of_le hp
  · simp
  obtain rfl | hp' := eq_or_lt_of_le hp'
  · simp
  have a := continuousReciprocal hp hp'
  have hq : 0 < 1-p := by linarith
  have hq' : 1-p < 1 := by linarith
  have b := continuousReciprocal hq hq'
  have c := continuousReciprocal (p := 1/2) (by norm_num) (by norm_num)
  have cmp : ∀ x ∈ Set.Icc (0:ℝ) 1,
      reciprocal (1/2) x + reciprocal (1/2) x ≤ reciprocal p x + reciprocal (1-p) x := by
    intro x hx
    unfold reciprocal
    rw [show (1 - (1:ℝ)/2)*x+1/2 = (((1-p)*x+p) + ((1-(1-p))*x+(1-p)))/2 by ring]
    have hx0 := hx.1
    exact add_inv (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx0) hq)
  have h := integral_mono_on zero_le_one (c.add c) (a.add b) cmp
  rw [integral_add c c, integral_add a b,
      integralReciprocal hp hp', integralReciprocal hq hq',
      integralReciprocal (p := 1/2) (by norm_num) (by norm_num)] at h
  rw [show (1-(1:ℝ)/2)⁻¹=2 by norm_num, show ((1:ℝ)/2)⁻¹=2 by norm_num,
      sub_sub_cancel] at h
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  unfold binEntropy
  have k := mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)
  have pa : p*(1-p)*((1-p)⁻¹*log p⁻¹) = p*log p⁻¹ := by
    rw [mul_assoc p, ← mul_assoc (1-p), mul_inv_cancel₀ hq.ne', one_mul]
  have pb : p*(1-p)*(p⁻¹*log (1-p)⁻¹) = (1-p)*log (1-p)⁻¹ := by
    rw [mul_comm p, mul_assoc (1-p), ← mul_assoc p, mul_inv_cancel₀ hp.ne', one_mul]
  rw [mul_add, mul_add, pa, pb] at k
  linarith
end Entropy

section Adaptive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Word (ι : Type*) := ι → Bool

def flip (i : ι) (x : Word ι) : Word ι := fun j => if i = j then !(x j) else x j

omit [Fintype ι] in
private theorem twice (i : ι) (x : Word ι) : flip i (flip i x) = x := by
  funext j
  by_cases h : i = j <;> simp [flip, h]

private def edge (x y : Word ι) : ℝ := ∑ i, if flip i x = y then 1 else 0

/-- Directed edges. For disjoint sets this counts one orientation. -/
def edges (P Q : Finset (Word ι)) : ℝ := ∑ x ∈ P, ∑ y ∈ Q, edge x y

private lemma reverse (P Q : Finset (Word ι)) : edges P Q = edges Q P := by
  unfold edges edge
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  have eq : flip i x = y ↔ flip i y = x := by
    constructor <;> intro h
    · rw [← h, twice]
    · rw [← h, twice]
  simp [eq]

private lemma rows (x : Word ι) (Q : Finset (Word ι)) :
    ∑ y ∈ Q, edge x y = ∑ i, if flip i x ∈ Q then (1:ℝ) else 0 := by
  unfold edge
  rw [sum_comm]
  simp

private lemma matching (P Q : Finset (Word ι)) (i : ι)
    (diff : ∀ x ∈ P, ∀ y ∈ Q, x i ≠ y i) : edges P Q ≤ P.card := by
  calc
    edges P Q ≤ ∑ _x ∈ P, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [rows, sum_eq_single_of_mem i (mem_univ i)]
      · split <;> norm_num
      · intro j _ hj
        have no : flip j x ∉ Q := fun h => diff _ hx _ h (by simp [flip,hj])
        simp [no]
    _ = _ := by simp

omit [Fintype ι] [DecidableEq ι] in
private lemma parts (P : Finset (Word ι)) (r : Word ι → Prop) [DecidablePred r] :
    ((P.filter r).card : ℝ) + (P.filter (fun x => ¬r x)).card = P.card := by
  simpa using sum_filter_add_sum_filter_not P r (fun _ => (1:ℝ))

private lemma splitRows (P Q : Finset (Word ι)) (r : Word ι → Prop) [DecidablePred r] :
    edges (P.filter r) Q + edges (P.filter (fun x => ¬r x)) Q = edges P Q :=
  sum_filter_add_sum_filter_not P r _

inductive Question (ι : Type*) where
  | bit (i : ι)
  | fixed (b : Bool)
  | neg (a : Question ι)
  | conj (a b : Question ι)

def Question.eval : Question ι → Word ι → Bool
  | .bit i, x => x i
  | .fixed b, _ => b
  | .neg a, x => !(a.eval x)
  | .conj a b, x => a.eval x && b.eval x

def Question.reads : Question ι → ℕ
  | .bit _ => 1
  | .fixed _ => 0
  | .neg a => a.reads
  | .conj a b => a.reads + b.reads

/-- Khrapchenko's estimate in a form that adds across a partition. -/
theorem rectangle (a : Question ι) (P Q : Finset (Word ι)) (t : ℝ)
    (left : ∀ x ∈ P, a.eval x = false) (right : ∀ y ∈ Q, a.eval y = true) :
    2*t*edges P Q ≤ t^2*a.reads + (P.card:ℝ)*Q.card := by
  induction a generalizing P Q with
  | bit i =>
    have diff : ∀ x ∈ P, ∀ y ∈ Q, x i ≠ y i := by
      intro x hx y hy
      have hx' : x i = false := left _ hx
      have hy' : y i = true := right _ hy
      simp [hx',hy']
    have first := matching P Q i diff
    have second := matching Q P i (fun y hy x hx => (diff x hx y hy).symm)
    rw [reverse Q P] at second
    have pos : 0 ≤ edges P Q := by
      unfold edges edge
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split <;> norm_num
    simp only [Question.reads,Nat.cast_one]
    nlinarith [mul_le_mul first second pos (by positivity), sq_nonneg (t-edges P Q)]
  | fixed b =>
    cases b
    · have no : Q = ∅ := by
        ext y
        simp only [notMem_empty, iff_false]
        exact fun hy => by simpa [Question.eval] using right _ hy
      simp [edges, no, Question.reads]
    · have no : P = ∅ := by
        ext x
        simp only [notMem_empty, iff_false]
        exact fun hx => by simpa [Question.eval] using left _ hx
      simp [edges, no, Question.reads]
  | neg a ih =>
    simp only [Question.eval, Bool.not_eq_false', Bool.not_eq_true'] at left right
    rw [reverse, mul_comm (P.card:ℝ)]
    exact ih Q P right left
  | conj a b u v =>
    let r := fun x => a.eval x = false
    have h := u (P.filter r) Q (fun _ hx => (mem_filter.mp hx).2)
      (fun y hy => (Bool.and_eq_true _ _ ▸ right y hy).1)
    have k := v (P.filter (fun x => ¬r x)) Q
      (fun x hx => (Bool.and_eq_false_iff.mp (left x (mem_filter.mp hx).1)).resolve_left
        (mem_filter.mp hx).2)
      (fun y hy => (Bool.and_eq_true _ _ ▸ right y hy).2)
    rw [← splitRows P Q r, ← parts P r, Question.reads, Nat.cast_add]
    linarith


inductive Tree (ι : Type*) (β : Type*) where
  | leaf (b : β)
  | ask (a : Question ι) (l r : Tree ι β)

variable {β : Type*}

def Tree.eval : Tree ι β → Word ι → β
  | .leaf b, _ => b
  | .ask a l r, x => if a.eval x = false then l.eval x else r.eval x

/-- Number of readings, summed over inputs. -/
def Tree.work : Tree ι β → Finset (Word ι) → ℝ
  | .leaf _, _ => 0
  | .ask a l r, P =>
    P.card * (a.reads:ℝ) +
    l.work (P.filter fun x => a.eval x = false) +
    r.work (P.filter fun x => ¬a.eval x = false)

/-- Sum of bit entropies of the successive answers, weighted by the
number of inputs reaching the question. -/
def Tree.information : Tree ι β → Finset (Word ι) → ℝ
  | .leaf _, _ => 0
  | .ask a l r, P =>
    (P.card:ℝ) * (Real.binEntropy
      ((P.filter fun x => a.eval x = false).card / (P.card:ℝ)) / Real.log 2) +
    l.information (P.filter fun x => a.eval x = false) +
    r.information (P.filter fun x => ¬a.eval x = false)

private lemma splitSquare (P : Finset (Word ι)) (r : Word ι → Prop) [DecidablePred r] :
    edges P P =
      2 * edges (P.filter r) (P.filter (fun x => ¬r x)) +
      edges (P.filter r) (P.filter r) +
      edges (P.filter (fun x => ¬r x)) (P.filter (fun x => ¬r x)) := by
  let A := P.filter r
  let B := P.filter (fun x => ¬ r x)
  have s : edges A P + edges B P = edges P P := splitRows P P r
  have t : edges A A + edges B A = edges P A := splitRows P A r
  have u : edges A B + edges B B = edges P B := splitRows P B r
  rw [reverse A P, reverse B P] at s
  rw [reverse B A] at t
  change edges P P = 2 * edges A B + edges A A + edges B B
  linarith

private lemma step (P : Finset (Word ι)) (a : Question ι) (t : ℝ) :
    let A := P.filter fun x => a.eval x = false
    let B := P.filter fun x => ¬a.eval x = false
    2*t*(2*edges A B) ≤ t^2*(P.card * (a.reads:ℝ)) +
      (P.card:ℝ) * (Real.binEntropy (A.card / (P.card:ℝ)) / Real.log 2) := by
  by_cases e : P = ∅
  · simp [e,edges]
  intro A B
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have h := rectangle a A B (t*P.card/2) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hy => (Bool.not_eq_false _).mp (mem_filter.mp hy).2)
  have eq : (A.card:ℝ) + B.card = P.card := parts P (fun x => a.eval x = false)
  have p : 0 ≤ A.card / (P.card:ℝ) := by positivity
  have q : A.card / (P.card:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hn).mpr
    linarith [(Nat.cast_nonneg (α := ℝ) B.card)]
  have z := mul_le_mul_of_nonneg_left (entropy_lower p q) hn.le
  have zz : (P.card:ℝ) * (4*(A.card/(P.card:ℝ))*(1 - A.card/(P.card:ℝ))) =
      4*(A.card:ℝ)*B.card / P.card := by
    rw [show (B.card:ℝ) = P.card - A.card by linarith]
    field_simp
  rw [zz] at z
  refine le_trans ?_ (add_le_add le_rfl z)
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  linarith

private lemma steps (T : Tree ι β) (P : Finset (Word ι)) (t : ℝ)
    (diff : ∀ x ∈ P, ∀ y ∈ P, T.eval x = T.eval y → edge x y = 0) :
    2*t*edges P P ≤ t^2*T.work P + T.information P := by
  induction T generalizing P with
  | leaf b =>
    have z : edges P P = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => diff x hx y hy rfl
    simp [Tree.work, Tree.information, z]
  | ask a l r u v =>
    let A := P.filter fun x => a.eval x = false
    let B := P.filter fun x => ¬a.eval x = false
    have h := u A (by
      intro x hx y hy hxy
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨hy,k⟩ := mem_filter.mp hy
      exact diff _ hx _ hy (by simp only [Tree.eval, h, k, if_true,hxy]))
    have k := v B (by
      intro x hx y hy hxy
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨hy,k⟩ := mem_filter.mp hy
      exact diff _ hx _ hy (by simp only [Tree.eval, if_neg h, if_neg k,hxy]))
    have z := step P a t
    rw [splitSquare P (fun x => a.eval x = false), Tree.work, Tree.information]
    unfold A at h
    unfold B at k
    dsimp only at z
    linarith

private lemma optimize {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 2*t*b ≤ t^2*a + c) : b^2 ≤ a*c := by
  obtain rfl | ha := eq_or_lt_of_le ha
  · by_cases hb : b = 0
    · simp [hb]
    · have h' := h ((c+1)/b)
      rw [mul_assoc, div_mul_cancel₀ _ hb] at h'
      linarith [h 0]
  · have h' := mul_le_mul_of_nonneg_right (h (b/a)) ha.le
    rw [mul_right_comm (2*(b/a)), mul_assoc 2, div_mul_cancel₀ b ha.ne',
        add_mul, mul_assoc ((b/a)^2), ← sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')] at h'
    linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem work_nonneg (T : Tree ι β) (P : Finset (Word ι)) : 0 ≤ T.work P := by
  induction T generalizing P with
  | leaf => exact le_rfl
  | ask a l r u v =>
    rw [Tree.work]
    exact add_nonneg (add_nonneg (by positivity) (u _)) (v _)

/-- Every tree whose output changes on each edge, in particular every
tree computing parity. The two factors are the expected number of
readings and the entropy of the path in bits. -/
theorem adaptive (T : Tree ι β)
    (changes : ∀ x i, T.eval (flip i x) ≠ T.eval x) :
    (Fintype.card ι : ℝ)^2 ≤
       (T.work univ / Fintype.card (Word ι)) *
       (T.information univ / Fintype.card (Word ι)) := by
  have d (x : Word ι) (_ : x ∈ (univ : Finset (Word ι)))
      (y : Word ι) (_ : y ∈ (univ : Finset (Word ι))) (e : T.eval x = T.eval y) :
      edge x y = 0 := by
    apply sum_eq_zero
    intro i _
    have h : flip i x ≠ y := fun h => changes x i ((congrArg T.eval h).trans e.symm)
    simp [h]
  have z := optimize (work_nonneg T univ) (fun t => steps T univ t d)
  have c : edges (univ : Finset (Word ι)) univ =
      (Fintype.card (Word ι) : ℝ)*Fintype.card ι := by
    unfold edges
    simp_rw [rows]
    simp
  rw [c] at z
  have n : 0 < (Fintype.card (Word ι):ℝ) := by positivity
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos n n)]
  linarith

/-- The sum of |A| log |A| over the leaves, using natural logarithms. -/
def Tree.leafMassLog : Tree ι β → Finset (Word ι) → ℝ
  | .leaf _, P => P.card * Real.log P.card
  | .ask a l r, P =>
    l.leafMassLog (P.filter fun x => a.eval x = false) +
    r.leafMassLog (P.filter fun x => ¬a.eval x = false)

private lemma unnormalize {a b : ℝ} (b0 : 0 < b) :
    b * (a/b * Real.log (a/b)⁻¹) = a * Real.log b - a * Real.log a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.log_inv, Real.log_div ha b0.ne',
    ← mul_assoc, mul_comm b, div_mul_cancel₀ a b0.ne']
  ring

private lemma chain {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = c) :
    c * Real.binEntropy (a/c) = c * Real.log c - a*Real.log a - b*Real.log b := by
  obtain h' | h' := eq_or_lt_of_le (show 0 ≤ c by linarith)
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [← h',a0,b0]
  · have sub : 1-a/c = b/c := by
      rw [← div_self h'.ne', ← sub_div]
      congr 1
      linarith
    rw [Real.binEntropy, sub, mul_add, unnormalize h', unnormalize h']
    rw [← h]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Entropy computed from the leaf frequencies gives the same value as
the sum of the successive costs. -/
theorem leaf_entropy (T : Tree ι β) (P : Finset (Word ι)) :
    T.information P =
      ((P.card:ℝ) * Real.log P.card - T.leafMassLog P) / Real.log 2 := by
  induction T generalizing P with
  | leaf => simp [Tree.information, Tree.leafMassLog]
  | ask a l r u v =>
    rw [Tree.information, Tree.leafMassLog, u, v, ← mul_div_assoc, ← add_div, ← add_div]
    rw [chain (by positivity) (by positivity) (parts P (fun x => a.eval x = false))]
    ring

def parity (x : Word ι) : ℕ := (∑ i, if x i then 1 else 0) % 2

theorem flip_parity (x : Word ι) (i : ι) : parity (flip i x) ≠ parity x := by
  have e : ∑ j ∈ univ.erase i, (if flip i x j then 1 else 0) =
      ∑ j ∈ univ.erase i, (if x j then 1 else 0) := by
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1.symm
    simp [flip, ne]
  unfold parity
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => if x j then 1 else 0)
    (mem_univ i), e]
  cases h : x i <;> simp [flip,h] <;> omega

theorem parity_tree (T : Tree ι ℕ) (correct : ∀ x, T.eval x = parity x) :
    (Fintype.card ι : ℝ)^2 ≤
       (T.work univ / Fintype.card (Word ι)) *
       (T.information univ / Fintype.card (Word ι)) :=
  adaptive T (fun x i => by rw [correct,correct]; exact flip_parity x i)

end Adaptive

section Translates

variable {ι α κ : Type*}

def productSum (Ω : Finset ι) (u v : ι → ℝ) := ∑ x ∈ Ω, u x * v x

private theorem packing (Ω : Finset ι) (A : Finset α)
    (g : ι → ℝ) (v : α → ι → ℝ) (η : ℝ) (hη : 0 < η)
    (sample : Ω.Nonempty)
    (small : productSum Ω g g ≤ Ω.card)
    (unit : ∀ i ∈ A, productSum Ω (v i) (v i) ≤ Ω.card)
    (far : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      productSum Ω (v i) (v j) ≤ η^2/2 * Ω.card)
    (near : ∀ i ∈ A, η * Ω.card ≤ productSum Ω g (v i)) :
    (A.card:ℝ) * η^2 ≤ 2 := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  have a : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hA)
  have b : 0 < (Ω.card:ℝ) := by exact_mod_cast card_pos.mpr sample
  let u := fun x => ∑ i ∈ A, v i x
  have main : (A.card:ℝ)*(η*Ω.card) ≤ productSum Ω g u := by
    unfold productSum u
    simp_rw [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum near
  have per (i : α) (hi : i ∈ A) :
      ∑ j ∈ A, productSum Ω (v i) (v j) ≤
        (Ω.card:ℝ) + A.card * (η^2/2 * Ω.card) := by
    calc
      _ ≤ ∑ j ∈ A, ((if i = j then (Ω.card:ℝ) else 0) + η^2/2 * Ω.card) := by
        apply sum_le_sum
        intro j hj
        by_cases eq : i = j
        · subst j
          simp only [if_true]
          exact (unit i hi).trans (le_add_of_nonneg_right (by positivity))
        · simpa [eq] using far i hi j hj eq
      _ = _ := by simp [sum_add_distrib, hi]
  have ub : productSum Ω u u ≤
      (A.card:ℝ) * ((Ω.card:ℝ) + A.card * (η^2/2 * Ω.card)) := by
    have eq : productSum Ω u u = ∑ i ∈ A, ∑ j ∈ A, productSum Ω (v i) (v j) := by
      unfold productSum u
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [eq]
    simpa [mul_add] using sum_le_sum per
  have cs : productSum Ω g u ^ 2 ≤ productSum Ω g g * productSum Ω u u := by
    simpa [productSum,sq] using sum_mul_sq_le_sq_mul_sq Ω g u
  have h := (pow_le_pow_left₀ (by positivity) main 2).trans
    (cs.trans (mul_le_mul small ub
      (sum_nonneg fun _ _ => mul_self_nonneg _) b.le))
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ)*(Ω.card:ℝ)^2 by positivity)
  linarith

/-- The table index is i. The setting b of the outside variables may
depend arbitrarily on i, and so may the sign of its correlation. -/
theorem translated_list (Ω : Finset ι) (A : Finset α)
    (g : ι → ℝ) (v : α → κ → ι → ℝ) (η : ℝ) (hη : 0 < η)
    (sample : Ω.Nonempty)
    (small : productSum Ω g g ≤ Ω.card)
    (unit : ∀ i ∈ A, ∀ b, productSum Ω (v i b) (v i b) ≤ Ω.card)
    (far : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ b c,
      |productSum Ω (v i b) (v j c)| ≤ η^2/2 * Ω.card)
    (near : ∀ i ∈ A, ∃ b, η * Ω.card ≤ |productSum Ω g (v i b)|) :
    (A.card:ℝ) * η^2 ≤ 2 := by
  classical
  let w (i : α) (hi : i ∈ A) := v i (Classical.choose (near i hi))
  let z (i : α) := if hi : i ∈ A then w i hi else (0 : ι → ℝ)
  let s (i : α) := if productSum Ω g (z i) < 0 then (-1 : ℝ) else 1
  have sign (i : α) : |s i| = 1 := by unfold s; split <;> norm_num
  let u := fun i x => s i * z i x
  have pu (i j : α) :
      |productSum Ω (u i) (u j)| = |productSum Ω (z i) (z j)| := by
    have h : productSum Ω (u i) (u j) = s i * s j * productSum Ω (z i) (z j) := by
      unfold productSum u
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    rw [h, abs_mul, abs_mul, sign, sign, one_mul, one_mul]
  apply packing Ω A g u η hη sample small
  · intro i hi
    apply (le_abs_self _).trans
    rw [pu, abs_of_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _)]
    simp only [z, dif_pos hi, w]
    exact unit i hi _
  · intro i hi j hj ne
    apply (le_abs_self _).trans
    rw [pu]
    simp only [z, dif_pos hi, dif_pos hj, w]
    exact far i hi j hj ne _ _
  · intro i hi
    have h : productSum Ω g (u i) = s i * productSum Ω g (z i) := by
      unfold productSum u
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    have signEq : s i * productSum Ω g (z i) = |productSum Ω g (z i)| := by
      unfold s
      split
      · next h => rw [abs_of_neg h,neg_one_mul]
      · next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]
    rw [h,signEq]
    simp only [z, dif_pos hi, w]
    exact Classical.choose_spec (near i hi)

end Translates

section Mask
variable {ι γ : Type*}

private lemma fourth_aux (z a : ℝ) (ha : 0 ≤ a) :
    3*a^2*z^2 ≤ z^4 + 2*a^3*|z| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg z) (sq_nonneg (|z|-a)))
    (add_nonneg (abs_nonneg z) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha))
  have q : |z|^4 = z^4 := by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]
  linarith [congrArg (fun x => a^2*x) (sq_abs z)]

/-- One mask simultaneously supplies a large sum of absolute signed
biases across the groups. Independence is only used to give the two
moment bounds, and no cross-group assumptions are needed. -/
theorem common_mask (Ω : Finset ι) (G : Finset γ) (Z : γ → ι → ℝ)
    (b : ℝ) (hb : 0 < b) (sample : Ω.Nonempty)
    (second : ∀ g ∈ G, ∑ x ∈ Ω, Z g x ^ 2 = Ω.card*b)
    (fourth : ∀ g ∈ G, ∑ x ∈ Ω, Z g x ^ 4 ≤ Ω.card*(3*b^2)) :
    ∃ x ∈ Ω, G.card * Real.sqrt (b/3) ≤ ∑ g ∈ G, |Z g x| := by
  let a := 3*Real.sqrt (b/3)
  have ha : 0 < a := by unfold a; positivity
  have sq : a^2 = 3*b := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have mean (g : γ) (hg : g ∈ G) :
      Ω.card * Real.sqrt (b/3) ≤ ∑ x ∈ Ω, |Z g x| := by
    have z := sum_le_sum (s := Ω) fun x _ => fourth_aux (Z g x) a ha.le
    rw [← mul_sum, sum_add_distrib, ← mul_sum, second g hg, sq] at z
    apply le_of_mul_le_mul_left _ (show 0 < 2*a^3 by positivity)
    rw [show 2*a^3*(Ω.card*Real.sqrt (b/3)) = 6*Ω.card*b^2 by
      rw [show Real.sqrt (b/3) = a/3 by unfold a; ring]
      rw [show 2*a^3*(Ω.card*(a/3)) = 2*(a^2)^2*Ω.card/3 by ring, sq]
      ring]
    linarith [fourth g hg]
  have all := sum_le_sum mean
  rw [sum_comm, sum_const, nsmul_eq_mul] at all
  by_contra! h
  have no := sum_lt_sum_of_nonempty sample h
  rw [sum_const, nsmul_eq_mul] at no
  linarith
end Mask

end Reuse23
end
