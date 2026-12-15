import Arithmetic.Bases.Types.RotaDenseMixDef
import Mathlib.Tactic.Positivity

/-! # Arithmetic margins for the repeated-basis construction -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

structure Size (n k h : ℕ) : Prop where
  large : 100 ≤ k
  many : 0 < h
  width : (k*h)^100 ≤ n

variable {n k h s N : ℕ}

lemma Size.pos (p : Size n k h) : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 100) p.large

lemma Size.npos (p : Size n k h) : 0 < n := lt_of_lt_of_le
  (pow_pos (Nat.mul_pos p.pos p.many) _) p.width

lemma Size.big (p : Size n k h) {a b : ℕ} (ha : a ≤ 100) (hb : b ≤ 100) :
    k^a * h^b ≤ n := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right p.pos ha)
    (Nat.pow_le_pow_right p.many hb)).trans ?_
  rw [← mul_pow]
  exact p.width

lemma Size.slots (p : Size n k h) (hm : n ≤ 3*k*h*N) : k^90*h^90 ≤ N := by
  apply Nat.le_of_mul_le_mul_left (c := 3*k*h) _ (Nat.mul_pos
    (Nat.mul_pos (by decide) p.pos) p.many)
  calc 3*k*h*(k^90*h^90)
    _ ≤ k*k*h*(k^90*h^90) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := p.large; omega)))
    _ = k^92*h^91 := by ring
    _ ≤ n := p.big (by decide) (by decide)
    _ ≤ 3*k*h*N := hm

lemma Size.slot (p : Size n k h) (hm : n ≤ 3*k*h*N) {a : ℕ} (ha : a ≤ 90) :
    k^a*h ≤ N := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right p.pos ha) ?_).trans (p.slots hm)
  simpa using (Nat.pow_le_pow_right p.many (by decide : 1 ≤ 90))

lemma Size.slot' (p : Size n k h) (hm : n ≤ 3*k*h*N) {a : ℕ} (ha : a ≤ 90) :
    k^a ≤ N := by
  exact (Nat.le_mul_of_pos_right _ p.many).trans (p.slot hm ha)

lemma Size.limit (p : Size n k h) : 4*k^2 ≤ n := by
  calc 4*k^2
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ (by have := p.large; omega)
    _ = k^3*h^0 := by ring
    _ ≤ n := p.big (by decide) (by decide)

def chunk (n k : ℕ) := n / (4*k^2)

lemma Size.chunk_pos (p : Size n k h) : 0 < chunk n k := by
  have hp := p.pos
  exact Nat.div_pos p.limit (by positivity)

lemma Size.chunk_le (p : Size n k h) : n ≤ 8*k^2 * chunk n k := by
  have he := Nat.div_add_mod n (4*k^2)
  have hu := Nat.mod_lt n (Nat.mul_pos (by decide : 0 < 4) (pow_pos p.pos 2))
  have hl := Nat.le_mul_of_pos_right (4*k^2) p.chunk_pos
  rw [show 8*k^2 = 2*(4*k^2) by ring,mul_assoc]
  unfold chunk at *
  omega

lemma Size.chunk_small (_p : Size n k h) : 4*k^2*chunk n k ≤ n :=
  Nat.mul_div_le n _

lemma Size.slice (p : Size n k h) {a : ℕ} (ha : n ≤ k*a) : chunk n k ≤ a := by
  have hp := p.pos
  have hb := (show k ≤ 4*k^2 by nlinarith [Nat.le_mul_of_pos_left k hp])
  exact Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right _ hb).trans p.chunk_small).trans ha) hp

lemma Size.extra (p : Size n k h) {a b : ℕ} (ha : 2*k^2*a+n ≤ 2*k^2*b) :
    a+chunk n k ≤ b := by
  have hp := p.pos
  apply Nat.le_of_mul_le_mul_left (c := 2*k^2) _ (by positivity)
  rw [mul_add]
  refine (Nat.add_le_add_left (?_ : 2*k^2*chunk n k ≤ n) _).trans ha
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (k^2) (by decide : 2 ≤ 4))).trans
    p.chunk_small

lemma Size.cost {ι : Type*} [Fintype ι] (p : Size n k h) (hi : Fintype.card ι = h)
    (hm : n ≤ 3*k*h*N) (f : ι → ℕ) (hs : k^17 * ∑ i, f i ≤ n*N) :
    2*k^13 * (∑ i, (f i / chunk n k + 1)) ≤ N := by
  let T := ∑ i, f i / chunk n k
  have hu : k^15*T ≤ 8*N := by
    apply Nat.le_of_mul_le_mul_left (c := k^2 * chunk n k) _ (Nat.mul_pos
      (pow_pos p.pos 2) p.chunk_pos)
    calc k^2 * chunk n k * (k^15*T)
      _ = k^17 * (chunk n k * T) := by ring
      _ ≤ k^17 * ∑ i, f i := Nat.mul_le_mul_left _ (by
        unfold T
        rw [mul_sum]
        exact sum_le_sum fun _ _ ↦ Nat.mul_div_le _ _)
      _ ≤ n*N := hs
      _ ≤ 8*k^2*chunk n k *N := Nat.mul_le_mul_right _ p.chunk_le
      _ = k^2 * chunk n k * (8*N) := by ring
  have hl := p.slot hm (by decide : 15 ≤ 90)
  have hk : 18 ≤ k^2 := by have := p.large; nlinarith
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,hi]
  change 2*k^13 * (T+h) ≤ N
  apply Nat.le_of_mul_le_mul_left (c := k^2) _ (pow_pos p.pos 2)
  rw [show k^2 * (2*k^13 * (T+h)) = 2 * (k^15*T + k^15*h) by ring]
  exact (show 2 * (k^15*T + k^15*h) ≤ 18*N from by omega).trans
    (Nat.mul_le_mul_right _ hk)

end Rota.Dense
