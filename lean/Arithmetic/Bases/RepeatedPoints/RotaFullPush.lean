import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Analysis.Convex.Birkhoff

/-! Finite push-forwards and the probability form of Birkhoff's theorem. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Full
open Girth

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

def push (D : Law α) (g : α → Ω) : Law Ω where
  mass y := D.prob (fun a => g a = y)
  nonneg y := sum_nonneg (fun a _ => mul_nonneg (D.nonneg a) (bit_nonneg _))
  total := by
    simp only [Law.prob,Law.avg,bit,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    simp [D.total]

theorem push_prob (D : Law α) (g : α → Ω) (P : Ω → Prop) :
    (push D g).prob P = D.prob (fun a => P (g a)) := by
  simp only [Law.prob,Law.avg,push,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (g a)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  simp

theorem push_range (D : Law α) (g : α → Ω) (y : Ω) (hy : 0 < (push D g).mass y) :
    ∃ a, g a = y := by
  by_contra! h
  simp [push,Law.prob,Law.avg,h] at hy

lemma prob_lower (D : Law α) (P : α → Prop) (x : α) (h : P x) : D.mass x ≤ D.prob P := by
  have hh := single_le_sum (f := fun a => D.mass a * bit (P a))
    (fun y _ => mul_nonneg (D.nonneg y) (bit_nonneg _)) (mem_univ x)
  dsimp only at hh
  rw [bit_of_true h,mul_one] at hh
  exact hh

theorem stochastic (A : Matrix α α ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    ∃ D : Law (Equiv.Perm α), ∀ i j, D.prob (fun p => p i = j) = A i j := by
  have h : A ∈ doublyStochastic ℝ α := mem_doublyStochastic_iff_sum.mpr ⟨hn,hr,hc⟩
  obtain ⟨w,hw,hw',he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  refine ⟨⟨w,hw,hw'⟩,fun i j => ?_⟩
  rw [← he,Matrix.sum_apply]
  simp only [Law.prob,Law.avg,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro p _
  simp [bit, Equiv.toPEquiv_apply]

omit [Fintype Ω] in
theorem prob_compose (D : Law (Equiv.Perm α)) (g : α → Ω) (i : α) (j : Ω) :
    D.prob (fun p => g (p i) = j) =
      ∑ k, if g k = j then D.prob (fun p => p i = k) else 0 := by
  calc
    _ = D.avg (fun p => ∑ k, if g k = j then bit (p i = k) else 0) := by
      apply Law.avg_congr
      intro p
      rw [sum_eq_single (p i)]
      · simp [bit]
      · intro k _ hk
        simp [hk.symm]
      simp
    _ = _ := by
      rw [Law.avg_sum]
      apply sum_congr rfl
      intro k _
      by_cases h : g k = j <;> simp [h,Law.prob]

end Rota.Full
