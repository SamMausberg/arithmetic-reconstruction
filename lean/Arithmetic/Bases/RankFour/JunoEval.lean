import Arithmetic.Bases.RankFour.JunoLogic
import Arithmetic.Bases.RankFour.JunoStatements

/-! Interpretation of the propositional variables by ranks of subsets of the nine labels. -/
noncomputable section
open Set
namespace Rota.Juno.Logic
open Rota.Delta

abbrev I := Fin 3
abbrev Grid (α : Type*) := I → I → α

def f3 (i : Nat) : I := ⟨i % 3, by omega⟩

@[simp] theorem f3_val (i : I) : f3 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

variable {α : Type*} (R : Rank α) (N : I → Rank α) (g : Grid α)

def lab (g : Grid α) (n : Nat) : α := g (f3 (n / 3)) (f3 n)

def val (R : Rank α) (N : I → Rank α) (g : Grid α) (n : Nat) : Prop :=
  if n < 10 then
    R {lab g (n - 1)} = 1
  else if n < 91 then
    let t := n - 10
    R {lab g (t / 9), lab g (t % 9)} = 2
  else if n < 334 then
    let t := n - 91
    N (f3 (t / 81)) {lab g (t / 9 % 9),lab g (t % 9)} = 2
  else
    let t := n - 334
    N (f3 (t / 729)) {lab g (t / 81 % 9),lab g (t / 9 % 9),lab g (t % 9)} = 3

@[simp] theorem lab_mod (n : Nat) : lab g (n % 9) = lab g n := by
  unfold lab
  congr 1 <;> apply Fin.ext <;> simp only [f3] <;> omega

@[simp] theorem lab_cell (i j : Nat) : lab g (cell i j) = g (f3 i) (f3 j) := by
  unfold lab cell
  congr 1 <;> apply Fin.ext <;> simp only [f3] <;> omega

@[simp] theorem val_l (a : Nat) : val R N g (l a) ↔ R {lab g a} = 1 := by
  unfold val l
  rw [if_pos (by omega),show 1 + a % 9 - 1 = a % 9 by omega, lab_mod]

theorem val_qRaw (a b : Nat) :
    val R N g (qRaw a b) ↔ R {lab g a,lab g b} = 2 := by
  unfold val qRaw
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [show (10 + 9 * (a % 9) + b % 9 - 10) / 9 = a % 9 by omega,
      show (10 + 9 * (a % 9) + b % 9 - 10) % 9 = b % 9 by omega, lab_mod,lab_mod]

theorem val_pRaw (i a b : Nat) :
    val R N g (pRaw i a b) ↔ N (f3 i) {lab g a,lab g b} = 2 := by
  unfold val pRaw
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  dsimp only
  generalize ht : 91 + 81 * (i % 3) + 9 * (a % 9) + b % 9 - 91 = t
  rw [show f3 (t / 81) = f3 i by apply Fin.ext; simp only [f3]; omega,
      show t / 9 % 9 = a % 9 by omega, show t % 9 = b % 9 by omega, lab_mod,lab_mod]

theorem val_hRaw (i a b c : Nat) :
    val R N g (hRaw i a b c) ↔ N (f3 i) {lab g a,lab g b,lab g c} = 3 := by
  unfold val hRaw
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  dsimp only
  generalize ht : 334 + 729 * (i % 3) + 81 * (a % 9) + 9 * (b % 9) + c % 9 - 334 = t
  rw [show f3 (t / 729) = f3 i by apply Fin.ext; simp only [f3]; omega,
      show t / 81 % 9 = a % 9 by omega, show t / 9 % 9 = b % 9 by omega,
      show t % 9 = c % 9 by omega, lab_mod,lab_mod,lab_mod]

@[simp] theorem val_q (a b : Nat) : val R N g (q a b) ↔ R {lab g a,lab g b} = 2 := by
  unfold q
  split <;> rw [val_qRaw]
  rw [pair_comm]

@[simp] theorem val_p (i a b : Nat) :
    val R N g (p i a b) ↔ N (f3 i) {lab g a,lab g b} = 2 := by
  unfold p
  split <;> rw [val_pRaw]
  rw [pair_comm]

@[simp] theorem val_h (i a b c : Nat) :
    val R N g (h i a b c) ↔ N (f3 i) {lab g a,lab g b,lab g c} = 3 := by
  unfold h
  split_ifs <;> rw [val_hRaw]
  all_goals
    apply Iff.of_eq
    congr 2
    ext
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto

@[simp] theorem val_own (j i : Nat) :
    val R N g (own j i) ↔ N (f3 j) {g (f3 i) 0,g (f3 i) 1,g (f3 i) 2} = 3 := by
  unfold own
  rw [val_h,lab_cell,lab_cell,lab_cell]
  rfl

@[simp] theorem val_row (r a b : Nat) :
    val R N g (row r a b) ↔ R {g (f3 r) (f3 a),g (f3 r) (f3 b)} = 2 := by
  unfold row
  rw [val_q, lab_cell, lab_cell]

@[simp] theorem val_good (r : Nat) :
    val R N g (good r) ↔ R {g (f3 r) 0,g (f3 r) 2} = 2 := by
  unfold good
  rw [val_row]
  rfl

@[simp] theorem val_col (i u v w : Nat) :
    val R N g (col i u v w) ↔
      N (f3 i) {g 0 (f3 (turn u i)),g 1 (f3 (turn v i)),g 2 (f3 (turn w i))} = 3 := by
  unfold col
  rw [val_h,lab_cell,lab_cell,lab_cell]
  rfl

end Rota.Juno.Logic
