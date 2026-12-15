import Arithmetic.Bases.Types.RotaDenseTemplateDef

/-!
# Nearby rational proportions with a common denominator

Back off one unit from every rounded-down coordinate, and allocate the
remaining mass to a single coordinate. The original proportions are an
explicit positive convex combination of these integral weight vectors.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

structure Nearby (a : κ → ℕ) (m S D : ℕ) (h : κ → ℕ) (s : κ → κ → ℕ) : Prop where
  lower : Fintype.card κ ≤ D
  upper : D < 2 * Fintype.card κ
  range : ∀ j, m ≤ h j ∧ h j < 2*m
  total : ∑ j, h j = m*D
  pos : ∀ j u, 0 < s j u
  sum : ∀ j, ∑ u, s j u = S
  near : ∀ j u, Nat.dist (m * s j u) (S * a u) ≤ m * D
  exact_sum : ∀ u, ∑ j, h j * s j u = D * (S * a u)

theorem nearby (a : κ → ℕ) (m S : ℕ) (hm : 0 < m) (ha : ∑ u, a u = m)
    (hS : ∀ u, 2*m ≤ S * a u) :
    ∃ D h s, Nearby a m S D h s := by
  have hκ : Nonempty κ := by
    by_contra! hh
    have : (∑ u, a u) = 0 := by simp
    omega
  let b (u) := S * a u / m - 1
  have hfloor (u) : 2 ≤ S * a u / m := (Nat.le_div_iff_mul_le hm).mpr (hS u)
  have hpos (u) : 0 < b u := by unfold b; have := hfloor u; omega
  have heq (u) : S * a u / m = b u + 1 := by unfold b; have := hfloor u; omega
  let h (u) := S*a u - m*b u
  have hbase (u) : m*b u + m ≤ S*a u := by
    have h0 := Nat.mul_div_le (S*a u) m
    rwa [heq u,mul_add,mul_one] at h0
  have he (u) : m*b u + h u = S*a u := by
    exact Nat.add_sub_of_le ((Nat.le_add_right _ _).trans (hbase u))
  have hrange (u) : m ≤ h u ∧ h u < 2*m := by
    have h1 := hbase u
    have h2 := Nat.lt_mul_div_succ (S*a u) hm
    rw [heq u,mul_add,mul_add,mul_one] at h2
    have := he u
    omega
  let D := S - ∑ u, b u
  have hsum := sum_congr (s₁ := univ) rfl (fun u _ ↦ he u)
  rw [sum_add_distrib,←mul_sum,←mul_sum,ha,mul_comm S] at hsum
  have hble : ∑ u, b u ≤ S := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans_eq hsum) hm
  have htotal : ∑ u, h u = m*D := by
    unfold D
    rw [Nat.mul_sub]
    omega
  have hlow : Fintype.card κ ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hm
    have hh := sum_le_sum (s := univ) (fun u _ ↦ (hrange u).1)
    rwa [sum_const,card_univ,smul_eq_mul,mul_comm,htotal] at hh
  have hhigh : D < 2 * Fintype.card κ := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun u _ ↦ (hrange u).2)
    rw [sum_const,card_univ,smul_eq_mul,htotal] at hh
    exact hh.trans_eq (by ring)
  let s (j u : κ) := b u + if j = u then D else 0
  refine ⟨D,h,s,hlow,hhigh,hrange,htotal,fun j u ↦ Nat.add_pos_left (hpos u) _,?_,?_,?_⟩
  · intro j
    simp only [s,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    exact Nat.add_sub_of_le hble
  · intro j u
    have hu : h u ≤ m*D := (single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ u)).trans_eq htotal
    rw [←he u]
    unfold s
    rw [mul_add,Nat.dist_add_add_left]
    by_cases hj : j = u
    · rw [if_pos hj,Nat.dist_eq_sub_of_le_right hu]
      exact Nat.sub_le _ _
    · rw [if_neg hj,mul_zero,Nat.dist_zero_left]
      exact hu
  · intro u
    simp only [s,mul_add,sum_add_distrib,←sum_mul,htotal,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,↓reduceIte]
    rw [←he u]
    ring

end Rota.Dense
