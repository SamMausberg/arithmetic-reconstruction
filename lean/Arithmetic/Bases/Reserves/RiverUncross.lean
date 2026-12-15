import Arithmetic.Bases.Reserves.RiverMinimax
import Mathlib.Data.Set.Card
/-!
# Uncrossing a price against finitely many submodular scores
-/
noncomputable section
namespace Rota.Girth.River.Prices
open Set
open scoped Classical

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

def chain (q : Set α → ℝ) := ∀ U V, 0 < q U → 0 < q V → U ⊆ V ∨ V ⊆ U

def square (U : Set α) : ℝ := (U.ncard : ℝ)^2

def edit (q : Set α → ℝ) (A B : Set α) (d : ℝ) (U : Set α) :=
  q U + (if U = A ∪ B then d else 0) + (if U = A ∩ B then d else 0) -
        (if U = A then d else 0) - (if U = B then d else 0)

lemma edit_price (q f : Set α → ℝ) (A B : Set α) (d : ℝ) :
    price (edit q A B d) f =
      price q f + d * (f (A ∪ B) + f (A ∩ B) - (f A + f B)) := by
  simp [price,edit,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

omit [Fintype α] in
lemma edit_nonneg {q : Set α → ℝ} (hq : ∀ U, 0 ≤ q U)
    {A B : Set α} (hne : A ≠ B) {d : ℝ} (hd : 0 ≤ d) (ha : d ≤ q A) (hb : d ≤ q B) :
    ∀ U, 0 ≤ edit q A B d U := by
  intro U
  have hh : 0 ≤ q U - (if U = A then d else 0) - (if U = B then d else 0) := by
    by_cases hua : U = A
    · subst U; simp [hne,ha]
    by_cases hub : U = B
    · subst U; simp [hua,hb]
    simp [hua,hub,hq]
  have h1 : 0 ≤ (if U = A ∪ B then d else 0) := by split <;> linarith
  have h2 : 0 ≤ (if U = A ∩ B then d else 0) := by split <;> linarith
  unfold edit
  linarith

lemma square_strict {A B : Set α} (ha : ¬ A ⊆ B) (hb : ¬ B ⊆ A) :
    square A + square B < square (A ∪ B) + square (A ∩ B) := by
  have h1 : ((A ∩ B).ncard : ℝ) < A.ncard := by
    exact_mod_cast ncard_lt_ncard (show A ∩ B ⊂ A from
      ⟨inter_subset_left,fun h ↦ ha (h.trans inter_subset_right)⟩)
  have h2 : ((A ∩ B).ncard : ℝ) < B.ncard := by
    exact_mod_cast ncard_lt_ncard (show A ∩ B ⊂ B from
      ⟨inter_subset_right,fun h ↦ hb (h.trans inter_subset_left)⟩)
  have he : ((A ∪ B).ncard : ℝ) + (A ∩ B).ncard = (A.ncard : ℝ) + B.ncard := by
    exact_mod_cast ncard_union_add_ncard_inter A B
  unfold square
  rw [eq_sub_of_add_eq he]
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

omit [Fintype Ω] in
lemma optimum (S : Ω → Set α → ℝ) (p : Set α → ℝ) (hp : ∀ U, 0 ≤ p U) :
    ∃ q : Set α → ℝ, (∀ U, 0 ≤ q U) ∧ (∀ a, price q (S a) ≤ price p (S a)) ∧
      ∀ q' : Set α → ℝ, (∀ U, 0 ≤ q' U) → (∑ U, q' U) = ∑ U, q U →
      (∀ a, price q' (S a) ≤ price q (S a)) → price q' square ≤ price q square := by
  let M := ∑ U, p U
  let K₀ := Icc (0 : Set α → ℝ) (fun _ ↦ M)
  let K₁ := {q : Set α → ℝ | ∑ U, q U = M}
  let K₂ := ⋂ a : Ω, {q : Set α → ℝ | price q (S a) ≤ price p (S a)}
  let K := (K₀ ∩ K₁) ∩ K₂
  have hc : IsCompact K := by
    apply IsCompact.inter_right (IsCompact.inter_right isCompact_Icc ?_)
    · apply isClosed_iInter
      intro a
      exact isClosed_le (by unfold price; fun_prop) continuous_const
    exact isClosed_eq (by fun_prop) continuous_const
  have hmem : ∀ q, (∀ U, 0 ≤ q U) → (∑ U, q U) = M →
      (∀ a, price q (S a) ≤ price p (S a)) → q ∈ K := by
    intro q hq hm hh
    refine ⟨⟨⟨hq,?_⟩,hm⟩,mem_iInter.mpr hh⟩
    intro U
    exact (Finset.single_le_sum (f:=q) (fun V _ ↦ hq V) (Finset.mem_univ U)).trans_eq hm
  obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn ⟨p,hmem _ hp rfl (fun _ ↦ le_rfl)⟩
    (show Continuous (fun q ↦ price q square) from by unfold price; fun_prop).continuousOn
  have hle : ∀ a, price q (S a) ≤ price p (S a) := mem_iInter.mp hq.2
  refine ⟨q,hq.1.1.1,hle,?_⟩
  intro q' hq' he hs
  exact hm (hmem q' hq' (he.trans hq.1.2) (fun a ↦ (hs a).trans (hle a)))

def Submodular (s : Set α → ℝ) :=
  ∀ A B, s (A ∪ B) + s (A ∩ B) ≤ s A + s B

omit [Fintype Ω] in
theorem uncross (S : Ω → Set α → ℝ) (hs : ∀ a, Submodular (S a))
    (p : Set α → ℝ) (hp : ∀ U, 0 ≤ p U) :
    ∃ q : Set α → ℝ, (∀ U, 0 ≤ q U) ∧ (∀ a, price q (S a) ≤ price p (S a)) ∧ chain q := by
  obtain ⟨q,hq,hle,hm⟩ := optimum S p hp
  refine ⟨q,hq,hle,?_⟩
  intro A B ha hb
  by_contra! h0
  let d := min (q A) (q B)
  have hd : 0 < d := lt_min ha hb
  have hne : A ≠ B := fun he ↦ h0.1 he.subset
  have hp' := edit_nonneg hq hne hd.le (min_le_left _ _) (min_le_right _ _)
  have he := edit_price q (fun _ ↦ 1) A B d
  have htot : (∑ U, edit q A B d U) = ∑ U, q U := by simpa [price] using he
  have hb' := hm _ hp' htot (fun a ↦ by
    rw [edit_price]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le
      (sub_nonpos.mpr (hs a A B))))
  rw [edit_price] at hb'
  exact (lt_add_of_pos_right _ (mul_pos hd (sub_pos.mpr (square_strict h0.1 h0.2)))).not_ge hb'

end Rota.Girth.River.Prices
