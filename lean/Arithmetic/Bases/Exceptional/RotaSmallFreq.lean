import Arithmetic.Bases.Arrays.RotaPartial
import Arithmetic.Bases.Triangles.RotaTriangleBalance

/-!
# Rare points and column incidences
The total number of omissions controls the number of points that occur
in too few input bases. Only these points are designated in the partial
rainbow theorem.
-/
noncomputable section
open scoped Classical
namespace Rota.Small
open Finset Triangle
variable {α X ι : Type*} [Fintype α] [Fintype X] [Fintype ι]
    {p : α → X} {c b : α → ι} {n d : ℕ}

structure Seats (p : α → X) (c : α → ι) (n : ℕ) : Prop where
  size : ∀ i, (fiber c i).ncard = n
  uniq : ∀ x y, c x = c y → p x = p y → x = y

def rare (n d : ℕ) (p : α → X) : Set X :=
  {u | (fiber p u).ncard + d < n}

lemma total (p : α → X) : ∑ u, (fiber p u).ncard = Fintype.card α := by
  have he (u : X) : (fiber p u).ncard = (univ.filter (fun x ↦ p x = u)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp [fiber]
  simp_rw [he]
  simpa using sum_card_fiberwise_eq_card_filter (univ : Finset α) univ p

omit [Fintype X] [Fintype α] in
lemma Seats.freq (h : Seats p c n) (hι : Fintype.card ι = n) (u : X) :
    (fiber p u).ncard ≤ n := by
  have hi : Set.InjOn c (fiber p u) := by
    intro x hx y hy he
    exact h.uniq x y he ((show p x = u from hx).trans (show p y = u from hy).symm)
  rw [← Set.ncard_image_of_injOn hi,← hι,← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

omit [Fintype X] in
lemma Seats.card (h : Seats p c n) (hι : Fintype.card ι = n) :
    Fintype.card α = n*n := by
  rw [← total c]
  simp [h.size,hι]

omit [Fintype ι] [Fintype α] in
lemma Seats.support (h : Seats p c n) (i : ι) : n ≤ Fintype.card X := by
  have hi : Set.InjOn p (fiber c i) := by
    intro x hx y hy he
    exact h.uniq x y ((show c x = i from hx).trans (show c y = i from hy).symm) he
  rw [← h.size i,← Set.ncard_image_of_injOn hi,← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

omit [Fintype α] in
lemma Seats.support' (h : Seats p c n) (hι : Fintype.card ι = n) : n ≤ Fintype.card X := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  exact h.support i

lemma rare_total (h : Seats p c n) (hι : Fintype.card ι = n) (d : ℕ) :
    (rare n d p).ncard * (d+1) + n*n ≤ Fintype.card X * n := by
  let T := rare n d p
  have hu (u : X) :
      (if u ∈ T then d+1 else 0) + (fiber p u).ncard ≤ n := by
    by_cases he : u ∈ T
    · rw [if_pos he]
      change (fiber p u).ncard + d < n at he
      omega
    rw [if_neg he,zero_add]
    exact h.freq hι u
  have hx := sum_le_sum (s := univ) fun u _ ↦ hu u
  rw [sum_add_distrib,total p,h.card hι,← sum_filter,sum_const,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul] at hx
  have he : (univ.filter (fun u ↦ u ∈ T)).card = T.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [he] at hx
  exact hx

lemma small_rare (h : Seats p c n) (hι : Fintype.card ι = n)
    (hm : 10^18*Fintype.card X ≤ (10^18+1)*n) :
    (rare n (n/10^9) p).ncard ≤ n/10^9 := by
  let d := n / 10^9
  have hu := rare_total h hι d
  have hl : n < 10^9 * (d+1) := by unfold d; omega
  have ht := Nat.mul_self_lt_mul_self hl
  have hv := Nat.mul_le_mul_right n hm
  by_contra hn
  have hk : d+1 ≤ (rare n d p).ncard := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
  have he := (Nat.add_le_add_right (Nat.mul_le_mul_right (d+1) hk) (n*n)).trans hu
  have hf := Nat.mul_le_mul_left (10^18) he
  rw [Nat.mul_assoc,Nat.mul_assoc] at hv
  rw [Nat.mul_add] at hf
  rw [Nat.mul_mul_mul_comm] at ht
  omega

end Rota.Small
