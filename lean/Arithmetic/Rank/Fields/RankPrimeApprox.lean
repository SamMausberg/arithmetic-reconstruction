import Arithmetic.Rank.Fields.RankPrimeEndpoint

namespace RankUniversal.Calendar
open Primrec
noncomputable section
namespace Digit
variable {ι : ℕ → Type*} (q : ∀ n, Machine (ι n))

def numerator (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*numerator e k + (q e).emit k

theorem numerator_prim (h : Primrec₂ (fun e k => (q e).emit k)) :
    Primrec₂ (numerator q) := by
  have h' : Primrec₂ (fun e (p : ℕ × ℕ) => 4*p.2 + (q e).emit p.1) :=
    Primrec₂.mk (nat_add.comp (nat_mul.comp (const 4) (snd.comp snd))
      (h.comp fst (fst.comp snd)))
  apply (nat_rec (const 0) h').of_eq
  intro e k
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]; rfl

theorem numerator_bound (e k : ℕ) : 3*numerator q e k + 1 ≤ 4^k := by
  induction k with
  | zero => simp [numerator]
  | succ k ih =>
    rw [numerator,pow_succ]
    have := (q e).emit_le k
    omega

theorem reward_eq (e k : ℕ) :
    (q e).reward k = (numerator q e k:ℝ)/4^k := by
  induction k with
  | zero => simp [Machine.reward_zero,numerator]
  | succ k ih =>
    rw [numerator,Machine.reward_step,ih,pow_succ]
    push_cast
    ring

def approximant (offset : ℕ → ℕ) (e k : ℕ) : ℕ :=
  (offset e+1)*4^k - numerator q e k

variable {offset : ℕ → ℕ}

theorem approximant_prim (h : Primrec₂ (fun e k => (q e).emit k)) (ho : Primrec offset) : Primrec₂ (approximant q offset) :=
  Primrec₂.mk (nat_sub.comp
    (nat_mul.comp (nat_add.comp (ho.comp fst) (const 1)) (Box.power_four.comp snd))
    ((numerator_prim q h).comp fst snd))

theorem approximation (offset : ℕ → ℕ) :
    Approximates (approximant q offset)
      (fun e => (offset e:ℝ)+(1-(q e).value)) := by
  intro e k
  have h : numerator q e k ≤ (offset e+1)*4^k := by
    rw [add_mul,one_mul]
    have := numerator_bound q e k
    omega
  have he := (q e).error_bound k
  rw [reward_eq q] at he
  rw [approximant,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity)]
  constructor <;> linarith only [he.1,he.2]

end Digit

variable (b : Box Unit)

abbrev sequence (e : ℕ) := active b (prime e)

theorem active_primitive : Primrec₂ (fun e k => (sequence b e).emit k) := by
  have h : Primrec₂ (fun e k => if k = 0 then 1 else if (prime e).factorial ≤ k then
      (positive b (prime e)).emit k else 0) := by
    exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1)
      (Primrec.ite (nat_le.comp (Search.factorial_prim.comp (prime_prim.comp fst)) snd)
        (b.emit_prim.comp (nat_sub.comp (prime_prim.comp fst) (const 2)) snd) (const 0)))
  apply h.of_eq
  rintro e (_|j)
  · rfl
  · rw [if_neg (Nat.succ_ne_zero _)]
    exact (active_emit b (prime_prime e) j).symm

theorem active_approximation (c : ℕ) :
    ∃ f, Primrec₂ f ∧ Approximates f (fun n => (c:ℝ)+(1-(sequence b n).value)) :=
  ⟨_,Digit.approximant_prim (sequence b) (active_primitive b) (const c),
    Digit.approximation (sequence b) _⟩

end
end RankUniversal.Calendar
