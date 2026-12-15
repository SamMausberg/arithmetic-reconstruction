import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer fibre counts and exact tests of a hidden parity

The first section proves the fibre bound for arbitrary square binary maps.
All character sums are unnormalised integers. The second section isolates
the finite counting step for adaptive queries.
-/
namespace Frontier14
open Finset
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
abbrev V (ι : Type*) := ι → 𝔽

variable {ι : Type*} [Fintype ι]

def sign (b : 𝔽) : ℤ := if b = 0 then 1 else -1

theorem sign_add (a b : 𝔽) : sign (a+b) = sign a * sign b := by
  revert a b
  decide

def χ (a x : V ι) : ℤ := sign (∑ i, a i * x i)

theorem χ_symm (a x : V ι) : χ a x = χ x a := by
  simp only [χ, mul_comm]

@[simp] theorem χ_zero (x : V ι) : χ 0 x = 1 := by simp [χ, sign]

theorem χ_add (a b x : V ι) : χ (a+b) x = χ a x * χ b x := by
  simp only [χ, Pi.add_apply, add_mul, sum_add_distrib, sign_add]

theorem χ_orthogonal (a : V ι) (h : a ≠ 0) : ∑ x, χ a x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  let e : V ι := fun j => if i = j then 1 else 0
  have he : χ a e = -1 := by
    simp [χ, e, sign, hi]
  have s := Equiv.sum_comp (Equiv.addRight e) (χ a)
  have p (x : V ι) : χ a (x+e) = -χ a x := by
    rw [χ_symm, χ_add, χ_symm e, he, χ_symm x]
    ring
  change ∑ x, χ a (x+e) = ∑ x, χ a x at s
  simp only [p, sum_neg_distrib] at s
  omega

theorem pair_sum (x y : V ι) :
    (∑ a, χ a x * χ a y) = if x = y then (Fintype.card (V ι) : ℤ) else 0 := by
  have p (a : V ι) : χ a x * χ a y = χ (x+y) a := by
    rw [χ_add, χ_symm a x, χ_symm a y]
  simp only [p]
  by_cases h : x = y
  · have add : x + y = 0 := by
      subst y
      ext i
      exact (by decide : ∀ b : 𝔽, b + b = 0) (x i)
    rw [if_pos h, add]
    simp
  · rw [if_neg h]
    apply χ_orthogonal
    intro eq
    apply h
    ext i
    exact (by decide : ∀ a b : 𝔽, a+b = 0 → a = b) _ _ (congrFun eq i)

/-- The square-sum test for a prefix. The unprescribed coordinates are H,
and w is the sign of the prescribed parity on the remaining coordinates. -/
theorem prefix_energy {X : Type*} [Fintype X] (H : X → V ι) (w : X → ℤ) :
    (∑ a, (∑ x, w x * χ a (H x)) ^ 2) =
      (Fintype.card (V ι) : ℤ) *
        ∑ x, ∑ y, if H x = H y then w x * w y else 0 := by
  have aux (x y : X) :
      (∑ a, w x * χ a (H x) * (w y * χ a (H y))) =
        (Fintype.card (V ι) : ℤ) * (if H x = H y then w x * w y else 0) := by
    have group (a : V ι) : w x * χ a (H x) * (w y * χ a (H y)) =
        w x * w y * (χ a (H x) * χ a (H y)) := by ring
    simp only [group, ← mul_sum, pair_sum]
    split <;> ring
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => aux x y


/-- Signed character count of an output, centred at the uniform count. -/
def coeff (F : V ι → V ι) (a : V ι) : ℤ := (∑ x, χ a (F x)) - ∑ x, χ a x

def fibre (F : V ι → V ι) (y : V ι) : ℕ := #{x | F x = y}

def defect (F : V ι → V ι) (y : V ι) : ℤ := ↑(fibre F y) - 1

theorem inverse (F : V ι → V ι) (y : V ι) :
    (∑ a, coeff F a * χ a y) = (Fintype.card (V ι) : ℤ) * defect F y := by
  simp only [coeff, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm, sum_comm (f := fun a x => χ a x * χ a y)]
  simp only [pair_sum]
  rw [Fintype.sum_ite_eq' y (fun _ => (Fintype.card (V ι) : ℤ))]
  simp [defect, fibre, ← sum_filter, mul_sub, mul_comm]

theorem total_defect (F : V ι → V ι) : ∑ y, defect F y = 0 := by
  simp only [defect, fibre, ← sum_boole, sum_sub_distrib]
  rw [sum_comm]
  simp

def missed (a : V ι) : Finset ι := {i | a i = 0}

theorem triple_ne_zero (a b c : V ι)
    (h : #(missed a) + #(missed b) + #(missed c) < Fintype.card ι) :
    a + b + c ≠ 0 := by
  have small : #(missed a ∪ missed b ∪ missed c) < #(univ : Finset ι) := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  simp [missed] at hi
  intro he
  exact (by decide : ∀ a b c : 𝔽, a ≠ 0 → b ≠ 0 → c ≠ 0 → a+b+c ≠ 0)
    _ _ _ hi.1 hi.2.1 hi.2.2 (congrFun he i)


/-- Any signed defect with no three surviving frequencies summing to zero
has vanishing third moment. -/
theorem cube_sum (F : V ι → V ι)
    (h : ∀ a b c, coeff F a ≠ 0 → coeff F b ≠ 0 → coeff F c ≠ 0 →
      a+b+c ≠ 0) : ∑ y, (defect F y)^3 = 0 := by
  let n : ℤ := Fintype.card (V ι)
  have pn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V ι))
  apply mul_left_cancel₀ (pow_ne_zero 3 pn.ne')
  rw [mul_zero, mul_sum]
  simp_rw [← mul_pow, show n = (Fintype.card (V ι) : ℤ) from rfl, ← inverse]
  simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  by_cases ha : coeff F a = 0
  · simp [ha]
  by_cases hb : coeff F b = 0
  · simp [hb]
  by_cases hc : coeff F c = 0
  · simp [hc]
  have z := χ_orthogonal (a + b + c) (h a b c ha hb hc)
  have p (y : V ι) :
      coeff F c * χ c y * (coeff F b * χ b y) * (coeff F a * χ a y)
        = coeff F a * coeff F b * coeff F c * χ (a+b+c) y := by
    rw [χ_add, χ_add]
    ring
  simp_rw [p]
  rw [← mul_sum, z, mul_zero]

theorem fibre_inequality (m : ℕ) :
    0 ≤ ((m : ℤ) - 1)^3 - (m - 1) ∧
    ((((m : ℤ) - 1)^3 - (m - 1)) = 0 → m ≤ 2) := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | m+3 =>
    have pos : 0 < (((m+3 : ℕ) : ℤ) - 1)^3 - (((m+3 : ℕ) : ℤ) - 1) := by
      push_cast
      ring_nf
      positivity
    exact ⟨pos.le, fun h => (pos.ne' h).elim⟩

/-- A triple-sum obstruction, without any hypothesis on the weights. -/
theorem two_of_no_triple (F : V ι → V ι)
    (h : ∀ a b c, coeff F a ≠ 0 → coeff F b ≠ 0 → coeff F c ≠ 0 →
      a+b+c ≠ 0) (y : V ι) : fibre F y ≤ 2 := by
  have tot : ∑ z, ((defect F z)^3 - defect F z) = 0 := by
    rw [sum_sub_distrib, cube_sum F h, total_defect, sub_zero]
  have nonneg (z : V ι) (_ : z ∈ univ) : 0 ≤ (defect F z)^3 - defect F z :=
    (fibre_inequality _).1
  exact (fibre_inequality _).2 ((sum_eq_zero_iff_of_nonneg nonneg).mp tot y (mem_univ y))

/-- Theorem 1.1, fibre conclusion. The promise is stated on the unnormalised
output character sums themselves. -/
theorem two_preimages (F : V ι → V ι) (c : ℕ) (hc : 3*c < Fintype.card ι)
    (law : ∀ a : V ι, a ≠ 0 → c < #(missed a) → ∑ x, χ a (F x) = 0)
    (y : V ι) : fibre F y ≤ 2 := by
  have bound (a : V ι) (ha : coeff F a ≠ 0) : #(missed a) ≤ c := by
    have h : a ≠ 0 := by
      rintro rfl
      simp [coeff] at ha
    by_contra! lt
    apply ha
    rw [coeff, law a h lt, χ_orthogonal a h, sub_zero]
  apply two_of_no_triple F _ y
  intro a b e ha hb he
  apply triple_ne_zero
  have := bound a ha
  have := bound b hb
  have := bound e he
  omega


/-- A face through zero, with precisely the coordinates in T free. -/
def embed (T : Finset ι) (x : V ↥T) : V ι :=
  fun i => if h : i ∈ T then x ⟨i,h⟩ else 0

theorem char_embed (a : V ι) (T : Finset ι) (x : V ↥T) :
    χ a (embed T x) = χ (fun i : ↥T => a i) x := by
  unfold χ
  congr 1
  rw [← sum_subset (subset_univ T), sum_subtype (p := fun i => i ∈ T) (F := inferInstanceAs (Fintype ↥T)) T (fun _ => Iff.rfl)]
  · simp [embed]
  · intro i _ hi
    simp [embed, hi]

theorem sum_embed (a : V ι) (T : Finset ι) :
    (∑ x : V ↥T, χ a (embed T x)) = if T ⊆ missed a then (2 : ℤ)^#T else 0 := by
  simp_rw [char_embed]
  have eq : (fun i : ↥T => a i) = (0 : V ↥T) ↔ T ⊆ missed a := by
    constructor
    · intro h i hi
      simpa [missed] using congrFun h ⟨i, hi⟩
    · intro h
      funext i
      simpa [missed] using h i.property
  split
  · next h => rw [eq.mpr h]; simp [V]
  · next h =>
    convert χ_orthogonal (ι := ↥T) (fun i => a i) (mt eq.mp h) using 1
    congr 2
    exact Subsingleton.elim _ _

/-- Summing the Fourier inversion formula over a face. -/
theorem face_sum (F : V ι → V ι) (T : Finset ι) :
    (2 : ℤ)^#T * (∑ a : V ι with T ⊆ missed a, coeff F a) =
    2 ^ Fintype.card ι * ∑ x : V ↥T, defect F (embed T x) := by
  have card : (Fintype.card (V ι) : ℤ) = 2 ^ Fintype.card ι := by simp [V]
  rw [← card, mul_sum (a := (Fintype.card (V ι) : ℤ))]
  simp_rw [← inverse]
  rw [sum_comm (f := fun x a => coeff F a * χ a (embed T x))]
  simp_rw [← mul_sum, sum_embed]
  simp [sum_filter, mul_ite, ite_mul, mul_sum, mul_comm]

theorem missed_inj (a b : V ι) (h : missed a = missed b) : a = b := by
  ext i
  have hi : i ∈ missed a ↔ i ∈ missed b := by rw [h]
  simp [missed] at hi
  exact (by decide : ∀ x y : 𝔽, (x = 0 ↔ y = 0) → x=y) _ _ hi


/-- Thm 1.1, granularity of every nonconstant bias in unnormalised form. -/
theorem granularity (F : V ι → V ι) (c : ℕ) (hc : c ≤ Fintype.card ι)
    (law : ∀ a : V ι, a ≠ 0 → c < #(missed a) → ∑ x, χ a (F x) = 0)
    (a : V ι) : (2 : ℤ)^(Fintype.card ι - c) ∣ coeff F a := by
  let k := Fintype.card ι - c
  let bad : Finset (V ι) := {b | ¬ (2 : ℤ)^k ∣ coeff F b}
  by_contra hx
  have ha : a ∈ bad := mem_filter.mpr ⟨mem_univ a, hx⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image bad (fun x => #(missed x)) ⟨a,ha⟩
  have no : ¬ (2 : ℤ)^k ∣ coeff F b := (mem_filter.mp hb).2
  have lim : #(missed b) ≤ c := by
    by_contra! lt
    apply no
    by_cases h : b = 0
    · subst b
      simp [coeff]
    rw [coeff, law b h lt, χ_orthogonal b h, sub_zero]
    exact dvd_zero _
  let s : Finset (V ι) := {x | missed b ⊆ missed x}
  have hmem : b ∈ s := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
  have others : (2 : ℤ)^k ∣ ∑ x ∈ s.erase b, coeff F x := by
    refine dvd_sum fun x h => ?_
    obtain ⟨ne, h'⟩ := mem_erase.mp h
    have sub : missed b ⊆ missed x := (mem_filter.mp h').2
    by_contra z
    have xb : x ∈ bad := mem_filter.mpr ⟨mem_univ _, z⟩
    exact ne (missed_inj b x (eq_of_subset_of_card_le sub (hm x xb))).symm
  have all : (2 : ℤ)^k ∣ ∑ x ∈ s, coeff F x := by
    have hsum := face_sum F (missed b)
    have eq : Fintype.card ι = #(missed b) + k + (c - #(missed b)) := by
      unfold k
      omega
    rw [eq, pow_add, pow_add, mul_assoc, mul_assoc] at hsum
    have hpos : (2 : ℤ)^#(missed b) ≠ 0 := by positivity
    exact ⟨_, mul_left_cancel₀ hpos hsum⟩
  rw [← sum_erase_add _ _ hmem] at all
  apply no
  simpa using dvd_sub all others


/-! ## A deterministic adaptive query tree after all samples are fixed

For each choice of the hidden bit retain a separate candidate set.
A query can have arbitrarily many possible replies. Off a list of
at most K guesses for the hidden vector it has one common reply.
-/
variable {X Q R : Type*}

inductive Strategy (Q R : Type*) : ℕ → Type _ where
  | halt : Bool → Strategy Q R 0
  | ask {q : ℕ} : Q → (R → Strategy Q R q) → Strategy Q R (q + 1)

def Strategy.run (answer : Q → R) : {q : ℕ} → Strategy Q R q → Bool
  | _, .halt t => t
  | _, .ask i branch => (branch (answer i)).run answer

/-- Even with arbitrary replies on a hit, at most qK vectors can escape
the transcript obtained from the common replies. -/
theorem one_path (answer : Bool → X → Q → R) (base : Q → R)
    (guesses : Q → Finset X) (K : ℕ) (lim : ∀ i, #(guesses i) ≤ K)
    (miss : ∀ t x i, x ∉ guesses i → answer t x i = base i)
    {q : ℕ} (tree : Strategy Q R q) :
    ∃ S : Finset X, #S ≤ q * K ∧
      ∀ t x, x ∉ S → tree.run (answer t x) = tree.run base := by
  induction tree with
  | halt b => exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  | @ask q i branch ih =>
    obtain ⟨S,hS,good⟩ := ih (base i)
    refine ⟨S ∪ guesses i, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hS (lim i))
    · intro t x hx
      simp only [mem_union, not_or] at hx
      simp only [Strategy.run, miss t x i hx.2]
      exact good t x hx.1

/-- Before averaging over coins, at least M - qK pairs are errors. -/
theorem adaptive_errors (answer : Bool → X → Q → R) (base : Q → R)
    (guesses : Q → Finset X) (K : ℕ) (lim : ∀ i, #(guesses i) ≤ K)
    (miss : ∀ t x i, x ∉ guesses i → answer t x i = base i)
    {q : ℕ} (tree : Strategy Q R q) (cand : Bool → Finset X) (M : ℕ)
    (size : ∀ t, #(cand t) = M) :
    M - q*K ≤ ∑ t : Bool, #{x ∈ cand t | tree.run (answer t x) ≠ t} := by
  obtain ⟨S,bound,same⟩ := one_path answer base guesses K lim miss tree
  let b := !(tree.run base)
  have sub : cand b \ S ⊆ {x ∈ cand b | tree.run (answer b x) ≠ b} := by
    intro x hx
    obtain ⟨hxin,hxout⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨hxin, ?_⟩
    rw [same b x hxout]
    unfold b
    cases tree.run base <;> decide
  apply le_trans _ (single_le_sum (f := fun t =>
    #{x ∈ cand t | tree.run (answer t x) ≠ t}) (fun _ _ => Nat.zero_le _) (mem_univ b))
  apply le_trans _ (card_le_card sub)
  have hcard := le_card_sdiff S (cand b)
  rw [size] at hcard
  omega


/-! ## The quadratic map on five bits

Encode a word in little-endian order by a natural number. We count
the words satisfying each of the 15 one- and two-bit tests by direct
substitution into the formulas in Proposition 1.2.
-/
namespace Five
def bit (x i : ℕ) : ℕ := x / 2^i % 2

def encode (x : ℕ) : ℕ :=
  let a := bit x 0
  let b := bit x 1
  let c := bit x 2
  let d := bit x 3
  let e := bit x 4
  (a*c+d)%2 + 2*((a*c+b*d+e+d*e)%2) + 4*((b*c+d+b*d+e+a*e)%2)
    + 8*((b*c+a*d+b*d+a*e+d*e)%2) + 16*((d+a*d+b*d+e+d*e)%2)

def outputs : List ℕ := (List.range 32).map encode

theorem five_zeros : outputs.count 0 = 5 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem pairwise :
    ∀ i j : Fin 5, i ≠ j →
      (outputs.map (fun y => bit y i)).count 1 = 16 ∧
      (outputs.map (fun y => bit y i * bit y j)).count 1 = 8 := by
  decide

end Five

end
end Frontier14
