import Arithmetic.Rank.Machines.RankUniversalOrbit
import Arithmetic.Rank.Profiles.NCPoly
import Mathlib.Data.Real.Archimedean

/-!
A parallel register language. Every register starts at zero and is at
most j at time j. A rule may either copy the current time, set a small
constant, read a register with unit increment or truncated decrement,
or branch on a zero test. Emission means that two designated registers
are both zero. They need not be distinct.
-/
namespace RankUniversal
open Module LinearMap

variable {ι R K W : Type*}

inductive Rule (ι : Type*) where
  | zero | one | time
  | copy (i : ι) | inc (i : ι) | dec (i : ι)
  | branch (i : ι) (isZero isPositive : Rule ι)
  deriving DecidableEq, Repr

namespace Rule
def val (j : ℕ) (a : ι → ℕ) : Rule ι → ℕ
  | .zero => 0
  | .one => 1
  | .time => j
  | .copy i => a i
  | .inc i => a i + 1
  | .dec i => a i - 1
  | .branch i y n => if a i = 0 then val j a y else val j a n

theorem bound {j : ℕ} {a : ι → ℕ} (ha : ∀ i, a i ≤ j) (r : Rule ι) : val j a r ≤ j+1 := by
  induction r with
  | zero => exact Nat.zero_le _
  | one => exact Nat.succ_pos _
  | time => exact Nat.le_succ _
  | copy i => exact (ha i).trans (Nat.le_succ _)
  | inc i => exact Nat.succ_le_succ (ha i)
  | dec i => rw [val]; have := ha i; omega
  | branch i y n hy hn => rw [val]; split <;> assumption

def op [OfNat R 1] [Add R] [Sub R] [Mul R] (Z Z' H : R) (X B : ι → R) :
    Rule ι → R
  | .zero => 1
  | .one => Z
  | .time => H
  | .copy i => X i
  | .inc i => Z * X i
  | .dec i => B i + Z' * X i * (1 - B i)
  | .branch i y n => op Z Z' H X B y * B i + op Z Z' H X B n * (1 - B i)

theorem eval_op {κ : Type*} [Ring R] (f : κ → R)
    (Z Z' H : NCPoly.Expr κ) (X B : ι → NCPoly.Expr κ) (r : Rule ι) :
    NCPoly.eval f (op Z Z' H X B r) = op (NCPoly.eval f Z) (NCPoly.eval f Z')
      (NCPoly.eval f H) (NCPoly.eval f ∘ X) (NCPoly.eval f ∘ B) r := by
  induction r <;> simp [op, *]

section Action
variable [Field K] [AddCommGroup W] [Module K W]

theorem action {G : Submodule K W} {Z Z' H : End K W} {X B : ι → End K W}
    {x : W} {j : ℕ} {a : ι → ℕ} (h : x ∈ orbit G Z (budget j))
    (hinv : ∀ y ∈ G, Z' (Z y) = y)
    (hh : H x = (Z^j) x)
    (ha : ∀ i, a i ≤ j)
    (hx : ∀ i, X i x = (Z^(a i)) x)
    (hb : ∀ i, B i x = if a i = 0 then x else 0) (r : Rule ι) :
    op Z Z' H X B r x = (Z^(val j a r)) x := by
  induction r with
  | zero => simp [op,val]
  | one => simp [op,val]
  | time => exact hh
  | copy i => exact hx i
  | inc i => rw [op,val,End.mul_apply,hx,pow_succ',End.mul_apply]
  | dec i =>
    rw [op,val,add_apply,End.mul_apply,sub_apply,End.one_apply,hb]
    cases hi : a i with
    | zero => simp
    | succ k =>
      have hk := ha i
      have hd := time_le j
      simp only [Nat.succ_ne_zero,if_false,sub_zero,zero_add,End.mul_apply,hx,
        hi,pow_succ',Nat.add_sub_cancel]
      exact hinv _ (along h (by omega))
  | branch i y n hy hn =>
    by_cases hi : a i = 0 <;>
      simp [op,val,End.mul_apply,hb,hi,hy,hn]

end Action
end Rule

structure Machine (ι : Type*) where
  update : ι → Rule ι
  first : ι
  second : ι

namespace Machine
variable (p : Machine ι)

def run : ℕ → ι → ℕ
  | 0 => fun _ => 0
  | j+1 => fun i => Rule.val j (run j) (p.update i)

theorem bounded (j : ℕ) : ∀ i, p.run j i ≤ j := by
  induction j with
  | zero => exact fun _ => le_rfl
  | succ j ih => exact fun i => Rule.bound ih (p.update i)

def emit (j : ℕ) : ℕ :=
  if p.run j p.first = 0 ∧ p.run j p.second = 0 then 1 else 0

theorem emit_le (j : ℕ) : p.emit j ≤ 1 := by unfold emit; split <;> simp

theorem emit_one (j : ℕ) : p.emit j = 1 ↔ p.run j p.first = 0 ∧ p.run j p.second = 0 := by
  simp [emit]

noncomputable def reward (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (p.emit j:ℝ) / 4^(j+1)

theorem reward_zero : p.reward 0 = 0 := by simp [reward]

theorem reward_step (k : ℕ) : p.reward (k+1) = p.reward k + (p.emit k:ℝ) / 4^(k+1) :=
  Finset.sum_range_succ _ _

theorem reward_mono : Monotone p.reward := by
  apply monotone_nat_of_le_succ
  intro k
  rw [reward_step]
  exact le_add_of_nonneg_right (by positivity)

end Machine
end RankUniversal
