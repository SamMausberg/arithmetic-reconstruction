import Arithmetic.Readers.StorageInstruction
import Arithmetic.Readers.StorageAverage

/-!
From two conditionally independent instructions to a per-cell entropy
inequality. A rule has three kinds of value, namely refusal, unrestricted
acceptance and acceptance of one specified letter.
-/
noncomputable section
open Real
open scoped Classical
namespace ExactStorage

abbrev Rule (A : Type*) := Option (Option A)

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

def Allows (r : Rule A) (a : A) : Prop := r = some none ∨ r = some (some a)

def mark (i : Option A) (r : Rule A) : ℝ := if r = some i then 1 else 0

def fee (r : Rule A) : ℝ :=
  match r with
  | none => 0
  | some none => 2
  | some (some _) => 1

lemma fee_nonneg (r : Rule A) : 0 ≤ fee r := by
  rcases r with (_|_|a) <;> norm_num [fee]

lemma mark_nonneg (i : Option A) (r : Rule A) : 0 ≤ mark i r := by
  unfold mark
  split <;> norm_num

variable [Fintype A]

lemma marks (i : Option A) : (∑ j, mark j (some i)) = 1 := by
  simp [mark]

lemma fee_eq (r : Rule A) : fee r = (∑ i, mark i r) + mark none r := by
  have hr (i : Option A) : (none : Rule A) ≠ some i := fun h => nomatch h
  rcases r with (_|_|a) <;> norm_num [mark,fee, Rule, Option.some_ne_none, hr]

variable [Fintype V]

/-- A vector of letter masses averaged on a coset. -/
def law (L : Submodule K V) (w : A → V → ℝ) (x : V) (a : A) := av L (w a) x

def hcond (L : Submodule K V) (w : A → V → ℝ) (x : V) := ent (law L w x)

lemma mass_law (L : Submodule K V) (w : A → V → ℝ) (x : V) :
    mass (law L w x) = av L (fun y => ∑ a, w a y) x := (av_sum L w x).symm

omit [Fintype A] in
lemma law_nonneg (L : Submodule K V) {w : A → V → ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (x : V) (a : A) : 0 ≤ law L w x a :=
  av_nonneg (hw a) L x

lemma av_hcond {G W : Submodule K V} (h : W ≤ G) {w : A → V → ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (x : V) :
    av G (hcond W w) x ≤ hcond G w x := by
  have p := av_ent_le (f := fun a => av W (w a)) G
    (fun a y => av_nonneg (hw a) W y) x
  simp only [av_absorb h] at p
  exact p

/-- Every positive mass lies on a letter accepted by the rule. -/
def Respects (w : A → V → ℝ) (X : V → Rule A) : Prop :=
  ∀ y a, w a y ≠ 0 → Allows (X y) a

def masked (X Y : V → Rule A) (i j : Option A) (w : A → V → ℝ) (a : A) (x : V) :=
  mark i (X x) * mark j (Y x) * w a x

omit [Fintype A] [Fintype V] [AddCommGroup V] in
lemma masked_nonneg {w : A → V → ℝ} (hw : ∀ a x, 0 ≤ w a x)
    (X Y : V → Rule A) (i j : Option A) (a : A) (x : V) :
    0 ≤ masked X Y i j w a x :=
  mul_nonneg (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)) (hw a x)

def ruleTable (L : Submodule K V) (w : A → V → ℝ) (X Y : V → Rule A) (x : V)
    (ij : Option A × Option A) := law L (masked X Y ij.1 ij.2 w) x

def ruleMass (L : Submodule K V) (X : V → Rule A) (x : V) (i : Option A) :=
  av L (fun y => mark i (X y)) x

lemma ruleMass_fee (L : Submodule K V) (X : V → Rule A) (x : V) :
    mass (ruleMass L X x) + ruleMass L X x none =
      av L (fun y => fee (X y)) x := by
  simp only [fee_eq, av_add, av_sum, mass, ruleMass]

lemma rule_joint (L : Submodule K V) {w : A → V → ℝ} {X Y : V → Rule A}
    (hx : Respects w X) (hy : Respects w Y) (x : V) :
    jointLaw (ruleTable L w X Y x) = law L w x := by
  funext a
  unfold jointLaw ruleTable law
  rw [← av_sum L (fun (ij : Option A × Option A) => masked X Y ij.1 ij.2 w a)]
  apply av_congr
  intro y _
  rw [Fintype.sum_prod_type]
  by_cases h : w a y = 0
  · simp [masked,h]
  have ex (r : Rule A) (hr : Allows r a) : (∑ i, mark i r) = 1 := by
    rcases hr with h|h <;> rw [h, marks]
  simp only [masked, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [ex _ (hx y a h), ex _ (hy y a h), one_mul, one_mul]

/-- The tests are independent under the uniform law conditional on G. -/
def IndependentRules (G : Submodule K V) (X Y : V → Rule A) : Prop :=
  ∀ i j x, av G (fun y => mark i (X y) * mark j (Y y)) x =
      ruleMass G X x i * ruleMass G Y x j

lemma valid_ruleTable {G : Submodule K V} {X Y : V → Rule A} {w : A → V → ℝ}
    (hw : ∀ a x, 0 ≤ w a x) (hu : ∀ x, (∑ a, w a x) ≤ 1)
    (hx : Respects w X) (hy : Respects w Y)
    (ind : IndependentRules G X Y) (x : V) :
    ValidTable (ruleMass G X x) (ruleMass G Y x) (ruleTable G w X Y x) := by
  refine ⟨fun i => av_nonneg (fun y => mark_nonneg i (X y)) G x,
    fun j => av_nonneg (fun y => mark_nonneg j (Y y)) G x,
    fun z a => law_nonneg G (masked_nonneg hw X Y z.1 z.2) x a, ?_, ?_, ?_⟩
  · intro i j
    unfold ruleTable
    rw [mass_law, ← ind i j x]
    refine av_mono ?_ G x
    intro y
    simp only [masked, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)) (hu y)
  · intro a j b h
    unfold ruleTable law
    rw [av_congr (g := fun _ => 0) x, av_const]
    intro y _
    by_cases z : w b y = 0
    · simp [masked,z]
    rcases hx y b z with e|e <;> simp [masked,mark,e,h]
  · intro i a b h
    unfold ruleTable law
    rw [av_congr (g := fun _ => 0) x, av_const]
    intro y _
    by_cases z : w b y = 0
    · simp [masked,z]
    rcases hy y b z with e|e <;> simp [masked,mark,e,h]

/-- When any known rule is restrictive, entropy is zero. -/
lemma rule_zero {W : Submodule K V} {w : A → V → ℝ} {X : V → Rule A}
    (hx : Respects w X) (fx : Fixed W X) (x : V) (h : X x ≠ some none) :
    hcond W w x = 0 := by
  have z (a : A) (hr : X x ≠ some (some a)) : law W w x a = 0 := by
    unfold law
    rw [av_congr (g := fun _ => 0) x, av_const]
    intro y hy
    by_contra hwa
    have p := hx y a hwa
    rw [fx y x hy] at p
    exact p.elim h hr
  cases e : X x with
  | none =>
    have he : law W w x = fun _ => 0 := funext fun a => z a (by simp [e])
    rw [hcond, he, ent_zero]
  | some a =>
    cases a with
    | none => exact (h e).elim
    | some b =>
      apply ent_single b
      intro a ha
      exact z a (by simp [e, Ne.symm ha])

lemma hcond_masked {W : Submodule K V} {w : A → V → ℝ} {X Y : V → Rule A}
    (hx : Respects w X) (hy : Respects w Y) (fx : Fixed W X) (fy : Fixed W Y) :
    hcond W w = hcond W (masked X Y none none w) := by
  funext x
  have h : law W (masked X Y none none w) x =
      fun a => mark none (X x) * mark none (Y x) * law W w x a := by
    funext a
    exact ((fx.comp (mark none)).mul (fy.comp (mark none))).av_mul (w a) x
  rw [hcond, hcond, h, ent_mul]
  by_cases e : X x = some none
  · by_cases d : Y x = some none
    · simp [mark,e,d]
    have hz := rule_zero hy fy x d
    unfold hcond at hz
    simp [hz]
  have hz := rule_zero hx fx x e
  unfold hcond at hz
  simp [hz]

/-- Entropy inequality for two tests on a coset. The fine observation
is allowed to contain more information than the two tests. -/
theorem two_tests {G W : Submodule K V} {X Y : V → Rule A} {w : A → V → ℝ}
    (hq : 2 ≤ Fintype.card A) (hw : ∀ a x, 0 ≤ w a x) (hu : ∀ x, (∑ a, w a x) ≤ 1)
    (h : W ≤ G) (hx : Respects w X) (hy : Respects w Y)
    (fx : Fixed W X) (fy : Fixed W Y) (ind : IndependentRules G X Y) (x : V) :
    av G (fun y => ∑ a, w a y) x * log (Fintype.card A) +
      hcond G w x + 2 * av G (hcond W w) x ≤
    av G (fun y => fee (X y)) x * av G (fun y => fee (Y y)) x * log (Fintype.card A) := by
  have p := (valid_ruleTable hw hu hx hy ind x).cost hq
  rw [rule_joint G hx hy x, mass_law, ruleMass_fee, ruleMass_fee] at p
  apply le_trans _ p
  rw [hcond_masked hx hy fx fy]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (av_hcond h (masked_nonneg hw X Y none none) x) (by norm_num))

end ExactStorage
end
