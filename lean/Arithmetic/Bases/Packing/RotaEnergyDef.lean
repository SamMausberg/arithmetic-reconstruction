import Arithmetic.Bases.Arrays.RotaPartial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Arithmetic.Bases.Arrays.RotaRebalanceCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The codegree potential on colour palettes

A packing with one exempt label has a zero-one colour incidence
matrix. Its row and column degrees are bounded by the designated rank.
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : ι → Finset ι} {r : ℕ} {I J : Finset ι}

def bit (A : Finset ι) (x : ι) : ℤ := if x ∈ A then 1 else 0

def cols (P : ι → Finset ι) (x : ι) := univ.filter fun j ↦ x ∈ P j

def N (P : ι → Finset ι) (x y : ι) : ℤ := ∑ j, bit (P j) x * bit (P j) y

def u (P : ι → Finset ι) (x j : ι) : ℤ := ∑ y ∈ P j, N P x y

def value (P : ι → Finset ι) : ℤ := ∑ x, ∑ y, N P x y ^ 2

structure Bounded (P : ι → Finset ι) (r : ℕ) : Prop where
  row : ∀ x, #(cols P x) ≤ r
  col : ∀ j, #(P j) ≤ r

structure Split (P : ι → Finset ι) (r : ℕ) (I J : Finset ι) : Prop extends Bounded P r where
  large : 200 ≤ r
  ihi : #I ≤ 2*r
  jhi : #J ≤ 2*r
  jlo : 199*r ≤ 100*#J
  diff : 200*#I ≤ 200*#J + r
  out : 198*r ≤ 100*#(Jᶜ)
  many : ∀ j ∈ J, 199*r ≤ 200*#(P j ∩ I)
  leak : ∀ j ∈ J, 200*#(P j \ I) ≤ r

structure Choice (P : ι → Finset ι) (r : ℕ) (j l : ι) (A E : Finset ι) : Prop where
  ne : j ≠ l
  size : #E < #A
  small : 100*#A ≤ 13*r
  inA : A ⊆ P j \ P l
  inB : P l \ E ⊆ P l \ P j
  high : ∀ x ∈ A, 34*(r:ℤ)^2 ≤ 100*u P x j
  low : ∀ x ∈ A, 100*u P x l ≤ 6*(r:ℤ)^2
  other : ∀ y ∈ P l \ E, 100*u P y j ≤ 12*(r:ℤ)^2

omit [Fintype ι] in
lemma bit_nonneg (A : Finset ι) (x : ι) : 0 ≤ bit A x := by
  unfold bit
  split <;> simp

lemma N_nonneg (P : ι → Finset ι) (x y : ι) : 0 ≤ N P x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)

lemma N_symm (P : ι → Finset ι) (x y : ι) : N P x y = N P y x := by
  unfold N
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma sum_bit (A : Finset ι) (f : ι → ℤ) :
    (∑ x, f x * bit A x) = ∑ x ∈ A, f x := by
  simp [bit]

omit [Fintype ι] in
lemma sum_bit_sub (A B : Finset ι) :
    (∑ x ∈ A, bit B x) = (#(A ∩ B) : ℤ) := by
  simp [bit]

lemma sum_N (P : ι → Finset ι) (x : ι) (A : Finset ι) :
    (∑ y ∈ A, N P x y) = ∑ j ∈ cols P x, (#(A ∩ P j) : ℤ) := by
  unfold N
  rw [sum_comm]
  simp_rw [← mul_sum,sum_bit_sub]
  simp [cols,bit,sum_filter]

lemma Bounded.N_le (h : Bounded P r) (x y : ι) : N P x y ≤ (r : ℤ) := by
  have he := sum_N P x {y}
  rw [sum_singleton] at he
  rw [he]
  have hu : (∑ j ∈ cols P x, (#({y} ∩ P j) : ℤ)) ≤ ∑ _j ∈ cols P x, (1 : ℤ) :=
    sum_le_sum fun j _ ↦ by
      have ha : #({y} ∩ P j) ≤ 1 := (card_le_card inter_subset_left).trans (card_singleton y).le
      exact_mod_cast ha
  exact hu.trans (by simpa using (show (#(cols P x) : ℤ) ≤ r by exact_mod_cast h.row x))

lemma Bounded.sum_N_le (h : Bounded P r) (x : ι) (A : Finset ι) :
    (∑ y ∈ A, N P x y) ≤ (#A : ℤ) * r := by
  simpa using sum_le_sum (s := A) (fun y _ ↦ h.N_le x y)

end Rota.Energy
