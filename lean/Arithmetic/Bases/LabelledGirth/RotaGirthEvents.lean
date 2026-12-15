import Arithmetic.Bases.LabelledGirth.RotaGirthHidden
import Arithmetic.Bases.LabelledGirth.RotaGirthFailure

/-! # From a failed arrangement to the three exceptional events -/
noncomputable section
open scoped Classical
namespace Rota.Girth
open Finset

namespace Law
variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] (μ : Law Ω) (ν : Law Ψ)

def pair : Law (Ω × Ψ) where
  mass w := μ.mass w.1 * ν.mass w.2
  nonneg w := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, ν.total, mul_one, μ.total]

lemma prob_pair (P : Ω × Ψ → Prop) :
    (μ.pair ν).prob P = μ.avg (fun x ↦ ν.prob (fun y ↦ P (x,y))) := by
  simp only [prob, avg, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

@[simp] lemma prob_const (P : Prop) : μ.prob (fun _ ↦ P) = bit P := μ.avg_const _

lemma prob_le_of_guard {P : Prop} {Q : Ω → Prop} {r : ℝ} (hr : 0 ≤ r)
    (h : P → μ.prob Q ≤ r) : μ.prob (fun x ↦ P ∧ Q x) ≤ r := by
  by_cases hp : P
  · simpa [hp] using h hp
  · simp [hp, hr]

lemma prob_exists_card {ι : Type*} [Fintype ι] {N : ℕ} {r : ℝ}
    (P : ι → Ω → Prop) (hN : Fintype.card ι ≤ N) (hr : 0 ≤ r)
    (h : ∀ i, μ.prob (P i) ≤ r) :
    μ.prob (fun w ↦ ∃ i, P i w) ≤ (N:ℝ) * r :=
  (μ.prob_exists_le_mul P h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hr)

end Law

variable {α ι : Type*} {n d a b p s₀ : ℕ} {t : ℝ} {M : Matroid α} {c : α → ι}

namespace PlantedData

variable (D : PlantedData n d a p M c)

def gapSet (j : ι) (H : Set α) := (D.F j \ H) \ D.Z j

lemma gap_sub (j : ι) (H : Set α) : D.gapSet j H ⊆ D.F j \ D.Z j :=
  fun _ h ↦ ⟨h.1.1,h.2⟩

/-- No doubly marked label meets a specified small complement. -/
def Small (s₀ : ℕ) (B C : Mask ι) : Prop :=
  ∃ (j : ι) (H : Candidates M (D.F j) (D.Z j) (D.F j \ D.Z j) s₀ s₀),
    p ≤ (D.gapSet j H).ncard ∧ Miss D.A B C j (D.gapSet j H)

/-- After exposing the outer marks, too much of a specified large complement
is hidden by the inner marks. -/
def LargeAt (s₀ : ℕ) (B : Mask ι) (j : ι) (s : ℕ) (C : Mask ι) : Prop :=
  s₀ < s ∧
    ∃ H : Candidates M (D.F j) (D.Z j) (D.visible B j) s₀ s,
      let Y := D.gapSet j H
      Y.ncard = s ∧ a * (Y ∩ movable D.A (frozen D.P B C) j).ncard + Y.ncard ≤ a * Y.ncard

def Large (s₀ : ℕ) (B C : Mask ι) : Prop :=
  ∃ (j : ι) (k : Fin (n^2)), D.LargeAt s₀ B j (k.val + 1) C

variable [Fintype α] [Fintype ι]

lemma exceptional (hlocal : LocalAssertion α ι) (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) (hno : ¬ Solved M c) (B C : Mask ι) :
    ¬ Good n a B ∨ D.Small s₀ B C ∨ (Good n a B ∧ D.Large s₀ B C) := by
  by_cases hB : Good n a B
  · right
    obtain ⟨j,H,hHF,hH,hrH,hp,hm,hvis,hlarge⟩ :=
      failure hlocal params hι hα hM hr hg hc D (frozen D.P B C)
        (fun _ _ ↦ Or.inl) (frozen_thin D params.big hB C) hno
    let Y := D.gapSet j H
    by_cases hy : Y.ncard ≤ s₀
    · left
      have hd : (D.F j \ D.Z j) \ H ⊆ Y := fun _ h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩
      refine ⟨j, ⟨H,hHF,hH,hrH,(Set.ncard_le_ncard hd).trans hy,hy⟩, hp, ?_⟩
      rintro ⟨i,k⟩ (h : k = j)
      subst k
      exact fun hx hbc ↦ hm i (Or.inr hbc) hx
    · right
      have hsub : D.visible B j \ H ⊆ Y ∩ movable D.A (frozen D.P B C) j :=
        fun _ h ↦ ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩, D.visible_movable B C j h.1⟩
      have hv := (Set.ncard_le_ncard hsub).trans hvis
      have hY : Y.ncard ≤ n^2 := by
        simpa [Nat.card_eq_fintype_card, hα] using Set.ncard_le_card Y
      let k : Fin (n^2) := ⟨Y.ncard - 1, by omega⟩
      have he : k.val + 1 = Y.ncard := by dsimp [k]; omega
      refine ⟨hB, j, k, ?_⟩
      rw [he]
      exact ⟨lt_of_not_ge hy, ⟨H,hHF,hH,hrH,hv,le_rfl⟩,rfl,hlarge (lt_of_not_ge hy)⟩
  · exact Or.inl hB

omit [Fintype ι] in
lemma card_candidates (hcount : CountAssertion α) (params : Params n d a b p s₀ t)
    (hα : Fintype.card α = n^2) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (j : ι) (Q : Set α) (hQ : Q ⊆ D.F j \ D.Z j)
    (hq : threshold n a ≤ Q.ncard) (s : ℕ) :
    Fintype.card (Candidates M (D.F j) (D.Z j) Q s₀ s) ≤ familySize n d p s := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hcount n d a b p s₀ t M _ _ _ s params hα hM hr hg (D.closed j) (D.high j)
    (D.spread j) hQ hq

end PlantedData
end Rota.Girth
