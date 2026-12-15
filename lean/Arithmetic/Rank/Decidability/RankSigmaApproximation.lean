import Arithmetic.Rank.Decidability.RankSigmaRunning

/-!
Uniformly primitive-recursive approximation at the second-level
hard family. Evaluating a value to prescribed precision can be easy
even when recognizing exact attainment is not computable.
-/
namespace RankUniversal
open Primrec
noncomputable section

def Approximates (f : ℕ → ℕ → ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ e k, 0 ≤ (f e k:ℝ)/4^k - g e ∧ (f e k:ℝ)/4^k - g e ≤ 1/(3*4^k)

namespace Box
variable (b : Box Unit)

def numerator (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*numerator e k + (b.closed e).slow.emit k

theorem numerator_prim : Primrec₂ b.numerator := by
  have h : Primrec₂ (fun e (p : ℕ × ℕ) => 4*p.2 + (b.closed e).slow.emit p.1) :=
    Primrec₂.mk (nat_add.comp (nat_mul.comp (const 4) (snd.comp snd))
      (b.emit_prim.comp fst (fst.comp snd)))
  apply (nat_rec (const 0) h).of_eq
  intro e k
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]; rfl

theorem numerator_bound (e k : ℕ) : 3*b.numerator e k + 1 ≤ 4^k := by
  induction k with
  | zero => simp [numerator]
  | succ k ih =>
    rw [numerator,pow_succ]
    have := (b.closed e).slow.emit_le k
    omega

theorem reward_eq (e k : ℕ) :
    (b.closed e).slow.reward k = (b.numerator e k:ℝ)/4^k := by
  induction k with
  | zero => simp [Machine.reward_zero,numerator]
  | succ k ih =>
    rw [numerator,Machine.reward_step,ih,pow_succ]
    push_cast
    ring

theorem power_four : Primrec (fun k : ℕ => 4^k) := by
  have h : Primrec₂ (fun _ a : ℕ => a*4) := Primrec₂.mk (nat_mul.comp snd (const 4))
  apply (nat_rec₁ 1 h).of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih,pow_succ]

def approximant (offset : ℕ → ℕ) (e k : ℕ) : ℕ :=
  (offset e+1)*4^k - b.numerator e k

variable {offset : ℕ → ℕ}

theorem approximant_prim (ho : Primrec offset) : Primrec₂ (b.approximant offset) :=
  Primrec₂.mk (nat_sub.comp
    (nat_mul.comp (nat_add.comp (ho.comp fst) (const 1)) (power_four.comp snd))
    (b.numerator_prim.comp fst snd))

theorem approximation (offset : ℕ → ℕ) :
    Approximates (b.approximant offset)
      (fun e => (offset e:ℝ)+(1-(b.closed e).slow.value)) := by
  intro e k
  have h : b.numerator e k ≤ (offset e+1)*4^k := by
    rw [add_mul,one_mul]
    have := b.numerator_bound e k
    omega
  have he := (b.closed e).slow.error_bound k
  rw [b.reward_eq] at he
  rw [approximant,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity)]
  constructor <;> linarith only [he.1,he.2]

end Box
end
end RankUniversal
