import Arithmetic.Rank.Fields.RankPrimeEvent
import Arithmetic.Rank.Decidability.RankStrictPulse

/-!
An explicit primitive recursive bijection between naturals and primes.
The bounded search is certified using the least prime factor of p!+1.
-/
namespace RankUniversal.Calendar
open Primrec
noncomputable section

abbrev prime (n : ℕ) := Nat.nth Nat.Prime n
abbrev index (m : ℕ) := Nat.count Nat.Prime m

theorem prime_prime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n

theorem index_prime (n : ℕ) : index (prime n) = n :=
  Nat.count_nth_of_infinite Nat.infinite_setOf_prime n

theorem prime_index {m : ℕ} (hm : m.Prime) : prime (index m) = m := Nat.nth_count hm

theorem prime_test : PrimrecPred Nat.Prime := by
  have hr : PrimrecRel (fun m n : ℕ => ¬(n % m = 0) ∨ m = 1) := by
    unfold PrimrecRel
    exact (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).not.or
      (Primrec.eq.comp fst (const 1))
  apply ((nat_le.comp (const 2) Primrec.id).and
      (hr.forall_lt.comp Primrec.id Primrec.id)).of_eq
  intro n
  simp only [Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero,imp_iff_not_or,id_eq]

theorem index_prim : Primrec index := by
  have hf : Primrec₂ (fun n a : ℕ => a + if Nat.Prime n then 1 else 0) :=
    Primrec₂.mk (nat_add.comp snd (Primrec.ite (prime_test.comp fst) (const 1) (const 0)))
  apply (nat_rec₁ 0 hf).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => dsimp only; rw [ih]; exact (Nat.count_succ Nat.Prime n).symm

theorem next_bound (n : ℕ) : prime (n+1) ≤ (prime n).factorial+1 := by
  let k := (prime n).factorial+1
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by unfold k; have := Nat.factorial_pos (prime n); omega)
  have hl : prime n < p := by
    by_contra! hh
    have hd : p ∣ (prime n).factorial := Nat.dvd_factorial hp.pos hh
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (Nat.minFac_dvd k))
  have hn : n < index p := by
    by_contra! hh
    exact hl.not_ge ((prime_index hp).symm.le.trans (Nat.nth_monotone Nat.infinite_setOf_prime hh))
  have hi : prime (n+1) ≤ p :=
    (Nat.nth_monotone Nat.infinite_setOf_prime hn).trans (prime_index hp).le
  exact hi.trans (Nat.minFac_le (Nat.succ_pos _))

theorem prime_prim : Primrec prime := by
  let r (z : ℕ × ℕ) (m : ℕ) := Nat.Prime m ∧ index m = z.1+1
  have hr : PrimrecRel r := by
    unfold PrimrecRel
    exact (prime_test.comp snd).and (Primrec.eq.comp (index_prim.comp snd)
      (nat_add.comp (fst.comp fst) (const 1)))
  have hf : Primrec₂ (fun n p : ℕ => Nat.findGreatest (r (n,p)) (p.factorial+1)) :=
    Primrec₂.mk (nat_findGreatest (nat_add.comp (Search.factorial_prim.comp snd) (const 1)) hr)
  apply (nat_rec₁ 2 hf).of_eq
  intro n
  induction n with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ n ih =>
    dsimp only
    rw [ih,Nat.findGreatest_eq_iff]
    refine ⟨next_bound n,fun _ => ⟨prime_prime _,index_prime _⟩,?_⟩
    rintro m h _ ⟨hm,he⟩
    have h' := prime_index hm
    rw [he] at h'
    exact h.ne h'

end
end RankUniversal.Calendar
