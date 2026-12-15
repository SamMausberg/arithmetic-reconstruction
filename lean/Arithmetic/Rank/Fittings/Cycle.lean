import Arithmetic.Rank.Fittings.Graph

/-!
Explicit permutations on two halves of N coordinates. The active part of each
half has even length 2⌊N/2⌋. There is either no reserved pair or one such pair.
All arguments here are finite arithmetic and are independent of the field.
-/

namespace RankGap.Graph922.Cycle

abbrev I (N : ℕ) := Bool × Fin N

variable {N : ℕ}

def size (N : ℕ) := 2 * (N / 2)

def next (x : I N) : I N :=
  if h : x.2.val < 2 * (N / 2) then
    if g : x.2.val + 1 < 2 * (N / 2) then
      (x.1, ⟨x.2.val+1,by omega⟩)
    else (!x.1,⟨0,by omega⟩)
  else x

def twice (x : I N) : I N :=
  if h : x.2.val < 2 * (N / 2) then
    if g : x.2.val + 2 < 2 * (N / 2) then
      (x.1, ⟨x.2.val+2,by omega⟩)
    else (!x.1,⟨x.2.val+2-2*(N/2),by omega⟩)
  else x

def toggle (x : I N) : I N :=
  if x.2.val < 2 * (N / 2) ∧ x.2.val % 2 = 0 then (!x.1,x.2) else x

def flip (x : I N) : I N := (!x.1,x.2)

def weave (x : I N) : I N :=
  if h : x.2.val < 2 * (N / 2) then
    if g : x.2.val < N / 2 then
      (false, ⟨2*x.2.val + (if x.1 then 1 else 0),by split <;> omega⟩)
    else
      (true, ⟨2*(x.2.val-N/2) + (if x.1 then 1 else 0),by split <;> omega⟩)
  else x

theorem flip_involutive : Function.Involutive (flip (N := N)) := by
  rintro ⟨b,i⟩
  simp [flip]

theorem toggle_involutive : Function.Involutive (toggle (N := N)) := by
  rintro ⟨b,i⟩
  unfold toggle
  split_ifs <;> simp_all

set_option maxHeartbeats 1500000 in
theorem next_injective : Function.Injective (next (N := N)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  cases b <;> cases c <;>
    simp only [next, Bool.not_true, Bool.not_false] at eq
  all_goals
    repeat' split at eq
  all_goals simp [Fin.ext_iff] at * <;> omega

set_option maxHeartbeats 1500000 in
theorem weave_injective : Function.Injective (weave (N := N)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  cases b <;> cases c <;> simp only [weave, Bool.false_eq_true, ↓reduceIte] at eq
  all_goals
    repeat' split at eq
  all_goals simp [Fin.ext_iff] at * <;> omega

set_option maxHeartbeats 1200000 in
theorem next_next (x : I N) : next (next x) = twice x := by
  obtain ⟨b,i⟩ := x
  cases b <;> simp only [next, twice]
  all_goals
    repeat' split
  all_goals simp [Fin.ext_iff] at * <;> try omega
  all_goals
    have enough : 0 + 1 < 2 * (N / 2) := by omega
    contradiction

set_option maxHeartbeats 1200000 in
theorem toggle_twice (x : I N) : toggle (twice x) = twice (toggle x) := by
  obtain ⟨b,i⟩ := x
  cases b <;> simp only [toggle, twice]
  all_goals
    repeat' split
  all_goals simp at * <;> omega

variable (hn : 0 < N)

def first0 : I N := (false,⟨0,hn⟩)
def first1 : I N := (false,⟨if N > 1 then 1 else 0,by split <;> omega⟩)
def reserve0 : I N := (false,⟨N-1,by omega⟩)
def reserve1 : I N := (decide (N % 2 = 1),⟨N-1,by omega⟩)

theorem reserve_swap (x : I N) :
    Equiv.swap (reserve0 hn) (reserve1 hn) x =
      if x.2.val < 2 * (N / 2) then x else flip x := by
  obtain ⟨b,i⟩ := x
  cases b <;> by_cases odd : N % 2 = 1 <;>
    simp [Equiv.swap_apply_def, reserve0, reserve1, odd, flip, Fin.ext_iff]
  all_goals
    repeat' split
  all_goals simp [Fin.ext_iff] at * <;> omega

set_option maxHeartbeats 2500000 in
theorem toggle_next (x : I N) :
    toggle (next x) = Equiv.swap (reserve0 hn) (reserve1 hn) (flip (next (toggle x))) := by
  rw [reserve_swap]
  obtain ⟨b,i⟩ := x
  cases b <;> simp only [toggle, next, flip]
  all_goals
    repeat' split
  all_goals simp at * <;> try omega

def firstSwap (x : I N) : I N :=
  if h : x.1 = false ∧ 2 ≤ N ∧ x.2.val < 2 then
    (false,⟨1-x.2.val, by omega⟩)
  else x

theorem first_swap (x : I N) :
    Equiv.swap (first0 hn) (first1 hn) x = firstSwap x := by
  obtain ⟨b,i⟩ := x
  cases b <;> by_cases big : N > 1 <;>
    simp [Equiv.swap_apply_def, first0, first1, firstSwap, big, Fin.ext_iff]
  all_goals
    repeat' split
  all_goals simp [Fin.ext_iff] at * <;> omega


set_option maxHeartbeats 5000000 in
theorem weave_next (x : I N) :
    weave (next x) = Equiv.swap (first0 hn) (first1 hn) (twice (weave x)) := by
  rw [first_swap]
  obtain ⟨b,i⟩ := x
  have cases' : 2*(N/2) ≤ i.val ∨ i.val + 1 < N/2 ∨ i.val + 1 = N/2 ∨
      (N/2 ≤ i.val ∧ i.val + 1 < 2*(N/2)) ∨ i.val + 1 = 2*(N/2) := by omega
  rcases cases' with h | h | h | ⟨h,k⟩ | h <;> cases b <;>
    simp (disch := omega) only [next, dif_pos, dif_neg, Bool.not_true, Bool.not_false] <;>
    simp (disch := omega) only [weave, dif_pos, dif_neg, Bool.false_eq_true, ↓reduceIte] <;>
    simp (disch := omega) only [twice, dif_pos, dif_neg, Bool.not_true, Bool.not_false] <;>
    simp (disch := omega) only [firstSwap, dif_neg] <;>
    simp [Fin.ext_iff] <;> try omega
  all_goals split <;> simp [Fin.ext_iff] <;> omega

end RankGap.Graph922.Cycle
