import Arithmetic.Bases.Paving.DeltaPaveFlow
import Arithmetic.Bases.Paving.DeltaPaveLocks

/-! Counting available swaps while protecting up to two chosen columns. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {R : Rank α} {B : ι → Set α} {A A' : ι → Fin n → α}
    {F G S : Set α} {P : Set (Fin n)} {I : Set ι} {v : ι × Fin n} {j l : Fin n}

def Stable {τ : Type*} (P : Set (Fin n)) (W : (ι → Fin n → α) → τ) : Prop :=
  ∀ A A', (∀ j ∈ P, column A j = column A' j) → W A = W A'

lemma Stable.turn_eq {τ : Type*} {W : (ι → Fin n → α) → τ} (h : Stable P W)
    (hj : j ∉ P) (hv : v.2 ∉ P) (A : ι → Fin n → α) :
    W (turn j v A) = W A :=
  h _ _ fun _ hk ↦ turn_col _ (ne_of_mem_of_not_mem hk hj) (ne_of_mem_of_not_mem hk hv)

lemma Proper.col_hits (h : Proper B A) (j : Fin n) (F : Set α) :
    {i | A i j ∈ F}.ncard = (column A j ∩ F).ncard := by
  refine ncard_congr (fun i _ ↦ A i j) (fun i hi ↦ ⟨column_mem A i j,hi⟩)
    (fun _ _ _ _ hh ↦ h.col j hh) ?_
  rintro _ ⟨⟨i,rfl⟩,hf⟩
  exact ⟨i,hf,rfl⟩

namespace Seed
variable [Fintype ι] (D : Seed R B n)

def space := {A | Proper B A ∧ Same D.L D.initial A}

def options (A : ι → Fin n → α) (P : Set (Fin n)) (j : Fin n) (I : Set ι) :=
  {v : ι × Fin n | v.1 ∈ I ∧ v.2 ∉ P ∧ Valid D.L A j v}

lemma mem : D.initial ∈ D.space := ⟨D.init,fun _ _ _ ↦ rfl⟩

lemma mem_turn (hA : A ∈ D.space) (h : Valid D.L A j v) : turn j v A ∈ D.space :=
  ⟨h.proper hA.1,hA.2.trans Subset.rfl h.same⟩

omit [Fintype ι] in
private lemma options_arith (Z : Light B n) {a b : ℕ}
    (h : b*n ≤ a + n*2 + 2*10^12*n + n*(2*10^12) + n*(n/10^26) + n*(n/10^26)) :
    (n/10 ≤ b → n^2 ≤ 16*a) ∧ (n ≤ 2*b → n^2 ≤ 4*a) := by
  have h₀ := Z.big
  have h₁ : (10^26) * (n*(n/10^26)) ≤ n^2 := by
    rw [mul_left_comm,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : 10^26*n ≤ n^2 := (Nat.mul_le_mul_right n h₀).trans_eq (pow_two n).symm
  constructor
  · intro hb
    have hh := Nat.mul_le_mul_right n (show n ≤ 11*b by omega)
    rw [← pow_two,mul_assoc] at hh
    omega
  intro hb
  have hh := Nat.mul_le_mul_right n hb
  rw [← pow_two,mul_assoc] at hh
  omega

variable [Fintype α]

lemma options_card (X : Input R B n) (Z : Light B n) (hA : A ∈ D.space)
    (hP : P.ncard ≤ 2) (j : Fin n) (I : Set ι) :
    (n/10 ≤ I.ncard → n^2 ≤ 16*(D.options A P j I).ncard) ∧
    (n ≤ 2*I.ncard → n^2 ≤ 4*(D.options A P j I).ncard) := by
  let V : Set (ι × Fin n) := univ ×ˢ P
  let W : Set (ι × Fin n) := rowsLocked D.L j ×ˢ univ
  let U : Set (ι × Fin n) := {v | A v.1 j ∈ column A v.2}
  let T := cells A (column A j)
  let O := D.options A P j I
  have hr : Fintype.card ι ≤ n := by have := X.rows; omega
  have hv : V.ncard ≤ n*2 := by
    rw [show V = univ ×ˢ P from rfl,ncard_prod,ncard_univ,Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul hr hP
  have hw : W.ncard ≤ 2*10^12*n := by
    rw [show W = rowsLocked D.L j ×ˢ univ from rfl,ncard_prod,ncard_univ,Nat.card_fin]
    exact Nat.mul_le_mul_right _ (D.thin j)
  have hu : U.ncard ≤ n*(n/10^26) := by
    rw [count_prod]
    exact (few (fun i ↦ Z.frequency hA.1 (A i j))).trans (Nat.mul_le_mul_right _ hr)
  have ht : T.ncard ≤ n*(n/10^26) := (hA.1.cells _).trans_le (Z.col_bound X hA.1 _)
  have hs : I ×ˢ univ ⊆ O ∪ V ∪ W ∪ D.L ∪ U ∪ T := by
    rintro v ⟨hi,_⟩
    by_cases ht : v ∈ T
    · exact .inr ht
    refine .inl ?_
    by_cases hu : v ∈ U
    · exact .inr hu
    refine .inl ?_
    by_cases hl : v ∈ D.L
    · exact .inr hl
    refine .inl ?_
    by_cases hw : (v.1,j) ∈ D.L
    · exact .inr ⟨hw,mem_univ _⟩
    refine .inl ?_
    by_cases hv : v.2 ∈ P
    · exact .inr ⟨mem_univ _,hv⟩
    exact .inl ⟨hi,hv,hw,hl,hu,ht⟩
  apply options_arith Z
  have he := ncard_le_ncard hs
  rw [ncard_prod,ncard_univ,Nat.card_fin] at he
  have := ncard_union_le O V
  have := ncard_union_le (O ∪ V) W
  have := ncard_union_le (O ∪ V ∪ W) D.L
  have := ncard_union_le (O ∪ V ∪ W ∪ D.L) U
  have := ncard_union_le (O ∪ V ∪ W ∪ D.L ∪ U) T
  have := D.thin.total
  rw [show D.options A P j I = O from rfl]
  omega

end Seed
end Rota.Delta.Pave
