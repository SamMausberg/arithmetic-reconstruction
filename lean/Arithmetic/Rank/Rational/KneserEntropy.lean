import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite cyclic dimension inequality

Summing the overlapping-window inequality over positions makes the
sequence concave in the length. Equality in an interior bound forces
the endpoint lower bound at every position.
-/
namespace RankGap.Kneser
open Finset

theorem slope {h : ℕ → ℕ} {m : ℕ}
    (hc : ∀ i : ℕ, i+2 ≤ m → h (i+2) + h i ≤ 2*h (i+1))
    (n : ℕ) (hn : n+1 ≤ m) : h 0 + n*h (n+1) ≤ (n+1)*h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := Nat.mul_le_mul_left (n+1) (hc n hn)
    change h 0 + (n+1)*h (n+2) ≤ (n+2)*h (n+1)
    nlinarith only [h₁,h₂]

theorem chord {h : ℕ → ℕ} {m s : ℕ}
    (hc : ∀ i : ℕ, i+2 ≤ m → h (i+2) + h i ≤ 2*h (i+1))
    (hs : 0 < s) (hm : s ≤ m) : s*h m + (m-s)*h 0 ≤ m*h s := by
  suffices hh : ∀ n, s ≤ n → n ≤ m → s*h n + n*h 0 ≤ n*h s + s*h 0 by
    have he := hh m hm le_rfl
    have h₀ := Nat.sub_add_cancel hm
    have h₁ : (m-s)*h 0 + s*h 0 = m*h 0 := by rw [← Nat.add_mul,h₀]
    omega
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => intro; exact le_rfl
  | succ n hn ih =>
    intro he
    have ha := Nat.mul_le_mul_left s (slope hc n he)
    have hb := Nat.mul_le_mul_left (n+1) (ih (by omega))
    apply Nat.le_of_mul_le_mul_left _ (hs.trans_le hn)
    nlinarith only [ha,hb]

theorem circ_sum {p : ℕ} (h : ℕ → ℕ) (hp : h p = h 0) :
    ∑ i ∈ range p, h (i+1) = ∑ i ∈ range p, h i := by
  have he := sum_range_succ' h p
  rw [sum_range_succ,hp] at he
  omega

theorem cyclic {p m s n r b : ℕ} (h : ℕ → ℕ → ℕ)
    (hp : 0 < p) (hs : 0 < s) (hm : s ≤ m)
    (period : ∀ j, h p j = h 0 j)
    (hzero : ∀ i, h i 0 = n)
    (hfull : ∀ i, 2*n ≤ h i m)
    (hcap : ∀ i, h i s + b ≤ r)
    (hsub : ∀ i j, j+2 ≤ m →
      h i (j+2) + h (i+1) j ≤ h i (j+1) + h (i+1) (j+1)) :
    (m+s)*n + m*b ≤ m*r ∧
      h 0 m ≤ 2*n + p*(m*r-((m+s)*n+m*b)) := by
  let H := fun j => ∑ i ∈ range p, h i j
  have hc (j) (hj : j+2 ≤ m) : H (j+2)+H j ≤ 2*H (j+1) := by
    have ha := sum_le_sum (s := range p) (fun i _ => hsub i j hj)
    rw [sum_add_distrib,sum_add_distrib, circ_sum (fun i => h i j) (period j),
      circ_sum (fun i => h i (j+1)) (period (j+1))] at ha
    rw [two_mul]
    exact ha
  have h₁ : H 0 = p*n := by simp [H,hzero]
  have h₂ : p*(2*n) ≤ H m := by
    simpa using sum_le_sum (s := range p) (fun i _ => hfull i)
  have h₃ : H s + p*b ≤ p*r := by
    simpa [sum_add_distrib] using sum_le_sum (s := range p) (fun i _ => hcap i)
  have hh : s*H m + m*(p*n)+m*(p*b) ≤ m*(p*r)+s*(p*n) := by
    have ha := chord hc hs hm
    rw [h₁] at ha
    have hb := Nat.mul_le_mul_left m h₃
    have he : (m-s)*(p*n) + s*(p*n) = m*(p*n) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel hm]
    nlinarith only [ha,hb,he]
  have hl : (m+s)*n+m*b ≤ m*r := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [hh,Nat.mul_le_mul_left s h₂]
  refine ⟨hl,?_⟩
  let e := m*r-((m+s)*n+m*b)
  have he : m*r = e + ((m+s)*n+m*b) := (Nat.sub_add_cancel hl).symm
  have hi : s*(H m-p*(2*n)) ≤ p*e := by
    have h₄ := congrArg (p * ·) he
    rw [Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [hh,h₄]
  have hu : H m - p*(2*n) ≤ p*e :=
    (Nat.le_mul_of_pos_left _ hs).trans hi
  have hh' : h 0 m + p*(2*n) ≤ 2*n + H m := by
    have h0 := mem_range.mpr hp
    have h' := sum_le_sum (s := (range p).erase 0) (fun i _ => hfull i)
    rw [show p*(2*n) = ∑ _i ∈ range p, 2*n by simp,
      ← add_sum_erase (range p) _ h0,show H m = ∑ i ∈ range p,h i m from rfl,← add_sum_erase (range p) _ h0]
    omega
  change h 0 m ≤ 2*n + p*e
  omega

end RankGap.Kneser
