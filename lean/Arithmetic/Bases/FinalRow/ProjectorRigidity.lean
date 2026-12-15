import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-! Rigidity of directed-edge evaluations of rank-one projectors.
The statement is independent of the combinatorial source of the
equations, of dimension (at least three), and of characteristic. -/
noncomputable section
namespace Rota.Projectors
open Finset
variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

structure System (J K : Type*) [Fintype J] [DecidableEq J] [Field K] where
  x : J → J → K
  u : J → J → K
  h : J → J → K
  w : J → K
  dual (b c : J) : (∑ i, u b i * x c i) = if b = c then 1 else 0
  complete (i j : J) : (∑ b, x b i * u b j) = if i = j then 1 else 0
  eqn (b i j : J) : i ≠ j → w b = x b i * u b i + h i j * (x b i * u b j)

namespace System
variable (S : System J K)

def d (b i : J) := S.w b - S.x b i * S.u b i

lemma trace (b : J) : (∑ i, S.x b i * S.u b i) = 1 := by
  simp_rw [mul_comm (S.x b _)]
  rw [S.dual b b, if_pos rfl]

lemma sum_d (b : J) : ∑ i, S.d b i = Fintype.card J * S.w b - 1 := by
  simp only [d,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,S.trace]

lemma component {i j : J} (b : J) (hij : i ≠ j) :
    S.d b i = S.h i j * (S.x b i * S.u b j) := by
  rw [d,S.eqn b i j hij,add_sub_cancel_left]

lemma apart (hn : 3 ≤ Fintype.card J) (i j : J) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hu : (univ : Finset J) ⊆ {i,j} := by
    intro a _
    by_cases he : a = i
    · simp [he]
    simp [h a he]
  have hc := card_le_card hu
  rw [card_univ] at hc
  have hp := card_insert_le i ({j} : Finset J)
  rw [card_singleton] at hp
  omega

lemma sum_weights (hn : 3 ≤ Fintype.card J) : ∑ b, S.w b = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨j,hj,_⟩ := apart hn i i
  have he (b : J) := S.eqn b i j hj.symm
  simp only [he,sum_add_distrib,← mul_sum,S.complete,ite_true,if_neg hj.symm,mul_zero,add_zero]

lemma weight_nonzero (hn : 3 ≤ Fintype.card J) : ∃ b, S.w b ≠ 0 := by
  by_contra! h
  have ht := S.sum_weights hn
  simp [h] at ht

lemma x_nonzero (hn : 3 ≤ Fintype.card J) {c : J} (hc : S.w c ≠ 0) (i : J) :
    S.x c i ≠ 0 := by
  obtain ⟨j,hj,_⟩ := apart hn i i
  intro hh
  apply hc
  rw [S.eqn c i j hj.symm,hh]
  simp

lemma u_nonzero {b i j : J} (ha : S.d b i ≠ 0) (hji : j ≠ i) : S.u b j ≠ 0 := by
  intro hu
  apply ha
  rw [S.component b hji.symm,hu,mul_zero,mul_zero]

/-- A nonzero difference forces two dual rows to agree up to a scalar
away from a single coordinate. The scalar is allowed to be zero. -/
lemma punctured (hn : 3 ≤ Fintype.card J) {b c i : J} (hc : S.w c ≠ 0) (ha : S.d b i ≠ 0) :
    ∃ r : K, ∀ j, j ≠ i → S.u c j = r * S.u b j := by
  refine ⟨(S.d c i * S.x b i) / (S.d b i * S.x c i),?_⟩
  intro j hj
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero ha (S.x_nonzero hn hc i)),
    S.component b hj.symm, S.component c hj.symm]
  ring

lemma punctured_dot {b c i : J} {r : K} (hr : ∀ j, j ≠ i → S.u c j = r * S.u b j)
    (a : J) : (S.u c i - r * S.u b i) * S.x a i =
    (if c = a then 1 else 0) - r * (if b = a then 1 else 0) := by
  rw [← S.dual,← S.dual,Finset.mul_sum,← sum_sub_distrib,sum_eq_single i]
  · ring
  · intro j _ hj
    rw [hr j hj,mul_assoc,sub_self]
  simp

lemma separated {b c i : J} {r : K} (hbc : b ≠ c)
    (hr : ∀ j, j ≠ i → S.u c j = r * S.u b j) :
    S.u c i ≠ r * S.u b i := by
  intro h
  have hh := S.punctured_dot hr c
  simp [h,hbc] at hh

lemma sparse (hn : 3 ≤ Fintype.card J) {b c i : J}
    (hc : S.w c ≠ 0) (hbc : b ≠ c) (ha : S.d b i ≠ 0)
    (a : J) (hab : a ≠ b) (hac : a ≠ c) : S.x a i = 0 := by
  obtain ⟨r,hr⟩ := S.punctured hn hc ha
  have hh := S.punctured_dot hr a
  rw [if_neg hac.symm, if_neg hab.symm, mul_zero, sub_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (S.separated hbc hr))

lemma unique (hn : 3 ≤ Fintype.card J) {b c i : J}
    (hc : S.w c ≠ 0) (hbc : b ≠ c) (ha : S.d b i ≠ 0) :
    ∀ k, k ≠ i → S.d b k = 0 := by
  intro k hki
  by_contra hk
  obtain ⟨r,hr⟩ := S.punctured hn hc ha
  obtain ⟨s,hs⟩ := S.punctured hn hc hk
  obtain ⟨j,hji,hjk⟩ := apart hn i k
  have he : r = s := mul_right_cancel₀ (S.u_nonzero ha hji)
    ((hr j hji).symm.trans (hs j hjk))
  exact S.separated hbc hr (by rw [he]; exact hs i hki.symm)

end System
end Rota.Projectors
