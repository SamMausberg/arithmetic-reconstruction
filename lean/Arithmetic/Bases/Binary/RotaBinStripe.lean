import Arithmetic.Bases.Binary.RotaBinWord

/-!
# Bit representation of a binary bilinear form

The coefficient with row indices i and k gets its own block of 1024 bits.
The two column indices determine a position inside that block. Exclusive-or
therefore adds coefficient vectors over the binary field.
-/
open Finset
namespace Rota.Field5.Binary
open Expansion

set_option exponentiation.threshold 1100

variable {α : Type*}

def xorL : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | a :: l, f => f a ^^^ xorL l f

theorem xorL_congr (l : List α) {f g : α → ℕ}
    (h : ∀ a ∈ l, f a = g a) : xorL l f = xorL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.forall_mem_cons] at h; rw [xorL,xorL,h.1,ih h.2]

theorem xorL_shift (l : List α) (f : α → ℕ) (m : ℕ) :
    (xorL l f) <<< m = xorL l (fun a ↦ f a <<< m) := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih =>
    rw [xorL,xorL,← ih]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftLeft,Nat.testBit_xor]
    cases decide (j ≥ m) <;> simp

theorem xorL_and (l : List α) (f : α → ℕ) (m : ℕ) :
    (xorL l f) &&& m = xorL l (fun a ↦ f a &&& m) := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih =>
    rw [xorL,xorL,← ih]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases m.testBit j <;> simp

theorem xorL_bit (l : List α) (f : α → ℕ) (j : ℕ) :
    scalar ((xorL l f).testBit j) = sumL l (fun a ↦ scalar ((f a).testBit j)) := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih => rw [xorL, sumL_cons, Nat.testBit_xor, scalar_xor, ih]

def pos (j l : Idx) := 1023 - 32 * weight j - weight l
def lane (i k : Idx) := 1024 * (5 * i.val + k.val)
def markMask : ℕ := 17085989725842971348033064660731939803663153312069221078274217086414495409716195030216665762198653709882084028449793872496403550176351768120677980861525005017346090604684403682852700148863188665545620045129734372218168746292168852560652069771092303855774081163407527875506260437487456482656413286400
def put (i k : Idx) (m : ℕ) := (m &&& markMask) <<< lane i k

theorem pos_lt (j l : Idx) : pos j l < 1024 := by unfold pos; omega
theorem mark_lt : markMask < 2^1024 := by decide +kernel
theorem mark_ok : ∀ j l : Idx, markMask.testBit (pos j l) = true := by decide +kernel
theorem pos_inj : ∀ j l j' l' : Idx, pos j l = pos j' l' ↔ j = j' ∧ l = l' := by
  decide +kernel

def eval (c : ℕ) (A B : Mat K) : K :=
  ∑ i : Idx, ∑ k : Idx, ∑ j : Idx, ∑ l : Idx,
    scalar (c.testBit (lane i k + pos j l)) * A i j * B k l

theorem eval_xor (p q : ℕ) (A B : Mat K) :
    eval (p ^^^ q) A B = eval p A B + eval q A B := by
  simp only [eval,Nat.testBit_xor,scalar_xor,add_mul,sum_add_distrib]

theorem eval_xorL (l : List α) (f : α → ℕ) (A B : Mat K) :
    eval (xorL l f) A B = sumL l (fun a ↦ eval (f a) A B) := by
  induction l with
  | nil => simp [eval,xorL]
  | cons a l ih => rw [xorL, sumL_cons, eval_xor, ih]

theorem bit_put (i k i' k' j l : Idx) (m : ℕ) :
    (put i k m).testBit (lane i' k' + pos j l) =
      if i' = i ∧ k' = k then m.testBit (pos j l) else false := by
  rw [put,Nat.testBit_shiftLeft]
  by_cases h : i' = i ∧ k' = k
  · rcases h with ⟨rfl,rfl⟩
    simp [Nat.testBit_and,mark_ok]
  rw [if_neg h]
  have hp := pos_lt j l
  by_cases hc : lane i' k' + pos j l ≥ lane i k
  · have he : 1024 ≤ lane i' k' + pos j l - lane i k := by
      have hn : 5*i'.val+k'.val ≠ 5*i.val+k.val := by
        intro he
        exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      unfold lane at hc ⊢
      rcases lt_or_gt_of_ne hn with ht | ht
      · omega
      · omega
    have hg := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (mark_lt.trans_le hg))]
    simp
  simp [hc]

theorem eval_put (i k : Idx) (m : ℕ) (A B : Mat K) :
    eval (put i k m) A B =
    ∑ j : Idx, ∑ l : Idx, scalar (m.testBit (pos j l)) * A i j * B k l := by
  unfold eval
  simp only [bit_put]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single k]
    · simp
    intro k' hk
    simp [hk]
  intro i' hi
  simp [hi]

abbrev Term := Pair × Pair

def unit (u : Term) := put u.1.1 u.2.1 (1 <<< pos u.1.2 u.2.2)

theorem eval_unit (u : Term) (A B : Mat K) :
    eval (unit u) A B = A u.1.1 u.1.2 * B u.2.1 u.2.2 := by
  rw [unit,eval_put]
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,pos_inj]
  rw [Fintype.sum_eq_single u.1.2]
  · rw [Fintype.sum_eq_single u.2.2]
    · simp
    intro l hl
    simp [Ne.symm hl]
  intro j hj
  simp [Ne.symm hj]

end Rota.Field5.Binary
