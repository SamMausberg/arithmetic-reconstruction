import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
Counts for the conditional circuit construction.

A local choice either transmits the bit unchanged with a correct wire
(K choices), flips it with a correct wire (one choice), or supplies
one of two opposite values with an incorrect wire.  For fixed input,
the vector of wire errors determines all guessed wires in circuit order.
The final guessed output is allowed to be any function of that vector.
-/

namespace Pinning

open Finset

abbrev Letter (K : ℕ) := Option (Fin K) ⊕ Bool
abbrev Tape (K n : ℕ) := Fin n → Letter K
abbrev Bits (n : ℕ) := Fin n → Bool

variable {K n : ℕ}

def bad : Letter K → Bool
  | .inl _ => false
  | .inr _ => true

def toggle : Letter K → Bool
  | .inl none => true
  | .inl (some _) => false
  | .inr b => b

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem one_step (K : ℕ) (v : Bool → ℤ) :
    (∑ i : Letter K, sign (toggle i) * v (bad i)) = (K - 1 : ℤ) * v false := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  simp [toggle, sign, bad]
  ring

/-- The signed count removes every nonzero error vector. -/
theorem transfer (K n : ℕ) (v : Bits n → ℤ) :
    (∑ t : Tape K n, (∏ i, sign (toggle (t i))) * v (fun i => bad (t i))) =
    (K-1 : ℤ)^n * v (fun _ => false) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Letter K)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
    have split (t : Tape K n) :
        (∑ a : Letter K,
          (∏ i, sign (toggle ((Fin.cons a t : Tape K (n+1)) i))) *
            v (fun i => bad ((Fin.cons a t : Tape K (n+1)) i))) =
        (K-1 : ℤ) * ((∏ i, sign (toggle (t i))) *
            v (Fin.cons false (fun i => bad (t i)))) := by
      rw [← one_step K (fun b => (∏ i, sign (toggle (t i))) *
            v (Fin.cons b (fun i => bad (t i))))]
      refine Finset.sum_congr rfl fun a _ => ?_
      have head : (fun i => bad ((Fin.cons a t : Tape K (n+1)) i)) =
          (Fin.cons (bad a) (fun i => bad (t i)) : Bits (n+1)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [Fin.prod_univ_succ, head]
      simp [mul_assoc]
    simp only [Fin.consEquiv_apply, split]
    rw [← Finset.mul_sum, ih (fun y => v (Fin.cons false y)), pow_succ']
    have e : (Fin.cons false (fun _ => false) : Bits (n+1)) = (fun _ => false) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e, mul_assoc]

theorem tape_size (K n : ℕ) :
    Fintype.card (Tape K n) = (K+3)^n := by
  simp [Tape, Letter, add_assoc]


def parity : (n : ℕ) → Bits n → Bool
  | 0, _ => false
  | n+1, b => xor (b 0) (parity n (fun i => b i.succ))

theorem sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> decide

theorem sign_parity (n : ℕ) (x : Bits n) :
    sign (parity n x) = ∏ i, sign (x i) := by
  induction n with
  | zero => simp [parity, sign]
  | succ n ih => rw [parity, sign_xor, Fin.prod_univ_succ, ih]

def output (f : Bits n → Bool) (t : Tape K n) : Bool :=
  xor (parity n (fun i => toggle (t i))) (f (fun i => bad (t i)))

def ones (K : ℕ) (f : Bits n → Bool) :=
  (univ.filter (fun t : Tape K n => output f t)).card

/-- Twice the count of completions with E=1.  No denominator and
no limiting argument intervene. -/
theorem count_one (K : ℕ) (f : Bits n → Bool) :
    2 * (ones K f : ℤ) = (K+3 : ℤ)^n - (K-1 : ℤ)^n * sign (f (fun _ => false)) := by
  have aux (b : Bool) : (2 : ℤ) * (if b then 1 else 0) = 1 - sign b := by
    cases b <;> decide
  have all : (∑ _ : Tape K n, (1 : ℤ)) = (K+3 : ℤ)^n := by
    rw [Finset.sum_const, card_univ, tape_size]
    simp
  unfold ones
  rw [← Finset.sum_boole, Finset.mul_sum]
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, all]
  congr 1
  simp only [output, sign_xor, sign_parity]
  exact transfer K n (fun e => sign (f e))

theorem count_compare {K : ℕ} (hK : 1 < K) (f : Bits n → Bool) :
    (K+3)^n < 2 * ones K f ↔ f (fun _ => false) = true := by
  have p : 0 < (K-1 : ℤ)^n := pow_pos (by omega) n
  have h := count_one K f
  have z : (K+3)^n < 2 * ones K f ↔
      (K+3 : ℤ)^n < 2 * (ones K f : ℤ) := by norm_cast
  rw [z, h]
  cases f (fun _ => false) <;> simp [sign, p, p.le]


/-- Averaging over fair seeds preserves the sign of the majority
exactly, even when the gap is one path in exponentially many. -/
theorem seeded_compare {K : ℕ} (hK : 1 < K) {U : Type*} [Fintype U]
    (f : U → Bits n → Bool) :
    (Fintype.card U) * (K+3)^n < 2 * ∑ u, ones K (f u) ↔
    Fintype.card U < 2 * (univ.filter (fun u => f u (fun _ => false))).card := by
  have aux (b : Bool) : sign b = 1 - (2 : ℤ) * (if b then 1 else 0) := by
    cases b <;> decide
  have p : 0 < (K-1 : ℤ)^n := pow_pos (by omega) n
  let A := ∑ u, ones K (f u)
  let B := (univ.filter (fun u => f u (fun _ => false))).card
  have h : 2 * (A : ℤ) = Fintype.card U * (K+3 : ℤ)^n -
       (K-1 : ℤ)^n * (Fintype.card U - 2 * (B : ℤ)) := by
    unfold A B
    rw [Nat.cast_sum, Finset.mul_sum]
    simp_rw [count_one, aux]
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
        ← Finset.mul_sum, Finset.sum_boole]
    simp
  have test : (Fintype.card U : ℤ) * (K+3 : ℤ)^n < 2 * (A : ℤ) ↔
      (Fintype.card U : ℤ) < 2 * (B : ℤ) := by
    rw [h]
    constructor
    · intro hlt
      by_contra! hge
      have v := mul_nonneg p.le (sub_nonneg.mpr hge)
      linarith
    · intro hlt
      have v := mul_neg_of_pos_of_neg p (sub_neg.mpr hlt)
      linarith
  exact_mod_cast test

/-- On a visible cube give even and odd words arbitrary weights.
Summing over one unobserved bit gives a constant. -/
theorem erase_one {R : Type*} [AddCommMonoid R]
    (w : Bool → R) (b : Bool) :
    (∑ a : Bool, w (xor a b)) = w false + w true := by
  cases b <;> rw [Fintype.sum_bool] <;> simp [add_comm]

/-- The posterior odds in the two branches. Here t bounds the
desired error and δ is the probability of the dummy event. -/
theorem no_witness {η D δ t : ℝ} (hη : 0 ≤ η) (hD : 0 < D)
    (hδ : 0 < δ) (ht : 0 ≤ t) (e : η ≤ t * (D * δ)) :
    η / (2 * η + D * δ) ≤ t := by
  have hp := mul_pos hD hδ
  apply (div_le_iff₀ (by linarith : 0 < 2 * η + D * δ)).mpr
  exact e.trans (mul_le_mul_of_nonneg_left (by linarith) ht)

/-- If the real event is sufficiently more frequent than the
dummy event, the opposite answer has probability at most t. -/
theorem has_witness {η D δ t p : ℝ} (hη : 0 ≤ η) (hD : 0 < D)
    (hδ : 0 < δ) (ht : 0 ≤ t) (hp : 0 < p)
    (e : η ≤ D * δ) (g : 2 * δ ≤ t * p) :
    1 - (η + D * p) / (2 * η + D * δ + D * p) ≤ t := by
  have hd := mul_pos hD hδ
  have hr := mul_pos hD hp
  rw [sub_le_comm]
  apply (le_div_iff₀ (by linarith : 0 < 2 * η + D * δ + D * p)).mpr
  have cmp := mul_le_mul_of_nonneg_left g hD.le
  have low := mul_nonneg ht (show 0 ≤ 2 * η + D * δ by linarith)
  linarith


end Pinning

namespace GuardChain

open scoped Classical
def Fields : List ℕ → Type
  | [] => Unit
  | d :: ds => (Bool × (Fin d → Bool)) × Fields ds

instance fieldsFintype (ds : List ℕ) : Fintype (Fields ds) := by
  induction ds with
  | nil => exact (inferInstance : Fintype Unit)
  | cons d ds ih =>
    letI := ih
    exact (inferInstance : Fintype ((Bool × (Fin d → Bool)) × Fields ds))

def Legal : (ds : List ℕ) → Bool → Fields ds → Prop
  | [], _, _ => True
  | d :: ds, p, ((b,y), r) =>
    (b = true → p = true) ∧ (∀ i : Fin d, y i = true → b = true) ∧ Legal ds b r

def blank : (ds : List ℕ) → Fields ds
  | [] => ()
  | _ :: ds => ((false, fun _ => false), blank ds)

theorem disabled (ds : List ℕ) (x : Fields ds) :
    Legal ds false x ↔ x = blank ds := by
  induction ds with
  | nil => exact iff_of_true trivial (Subsingleton.elim (α := Unit) _ _)
  | cons d ds ih =>
    change (Bool × (Fin d → Bool)) × Fields ds at x
    rcases x with ⟨⟨b, y⟩, r⟩
    change Legal (d :: ds) false _ ↔ ((b,y),r) = ((false,fun _ => false), blank ds)
    cases b
    · simp [Legal, ih, funext_iff]
    · simp [Legal]

abbrev Valid (ds : List ℕ) (p : Bool) := {x : Fields ds // Legal ds p x}

def extend (d : ℕ) (ds : List ℕ) :
    Unit ⊕ ((Fin d → Bool) × Valid ds true) → Valid (d :: ds) true
  | .inl _ => ⟨blank (d :: ds), by simp [Legal, blank, disabled]⟩
  | .inr (y,r) => ⟨((true,y), r.val), by simp [Legal, r.property]⟩

theorem bijective (d : ℕ) (ds : List ℕ) : Function.Bijective (extend d ds) := by
  constructor
  · rintro (a | ⟨y,r⟩) (b | ⟨z,s⟩) h
    · rfl
    · have e : ((false,fun _ : Fin d => false),blank ds) = ((true,z),s.val) :=
        congrArg Subtype.val h
      simp at e
    · have e : ((true,y),r.val) = ((false,fun _ : Fin d => false),blank ds) :=
        congrArg Subtype.val h
      simp at e
    · have e : ((true,y),r.val) = ((true,z),s.val) := congrArg Subtype.val h
      simpa [Subtype.ext_iff] using e
  · intro x
    rcases x with ⟨x,h⟩
    change (Bool × (Fin d → Bool)) × Fields ds at x
    rcases x with ⟨⟨b,y⟩, r⟩
    cases b
    · exact ⟨.inl (), Subtype.ext ((disabled _ _).mp (by
          simp only [Legal] at h ⊢
          exact ⟨by simp, h.2⟩)).symm⟩
    · exact ⟨.inr (y, ⟨r, h.2.2⟩), rfl⟩

theorem disabled_count (ds : List ℕ) : Fintype.card (Valid ds false) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨blank ds, (disabled _ _).mpr rfl⟩, fun x => Subtype.ext ((disabled _ _).mp x.property)⟩

def gain : List ℕ → ℕ
  | [] => 1
  | d :: ds => 1 + 2^d * gain ds

theorem enabled_count (ds : List ℕ) :
    Fintype.card (Valid ds true) = gain ds := by
  induction ds with
  | nil =>
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨(), trivial⟩, fun x => Subtype.ext (Subsingleton.elim (α := Unit) _ _)⟩
  | cons d ds ih =>
    rw [← Fintype.card_congr (Equiv.ofBijective _ (bijective d ds))]
    simp [ih, gain]

/-- Construct the chain by binary recursion. Each step needs one
or two new prefix bits and at most one new freely switched bit. -/
theorem build (L m : ℕ) (hm : 0 < m) (hL : m ≤ 2^L) :
    ∃ ds : List ℕ, gain ds = m ∧ ds.length + ds.sum ≤ 3 * L := by
  induction L generalizing m with
  | zero =>
    rw [pow_zero] at hL
    exact ⟨[], by simp [gain]; omega, by simp⟩
  | succ L ih =>
    by_cases one : m = 1
    · exact ⟨[], one.symm, by simp⟩
    by_cases two : m = 2
    · exact ⟨[0], two.symm, by simp; omega⟩
    rw [pow_succ] at hL
    obtain ⟨ds, hd, hk⟩ := ih ((m-1)/2) (by omega) (by omega)
    by_cases odd : m = 1 + 2*((m-1)/2)
    · exact ⟨1 :: ds, by simp [gain, hd]; omega, by simp; omega⟩
    · exact ⟨0 :: 1 :: ds, by simp [gain, hd]; omega, by simp; omega⟩

theorem exact_weight (L m : ℕ) (hm : 0 < m) (hL : m ≤ 2^L) :
    ∃ ds : List ℕ, ds.length + ds.sum ≤ 3 * L ∧
        Fintype.card (Valid ds false) = 1 ∧ Fintype.card (Valid ds true) = m := by
  obtain ⟨ds, e, b⟩ := build L m hm hL
  exact ⟨ds, b, disabled_count ds, (enabled_count ds).trans e⟩


end GuardChain
