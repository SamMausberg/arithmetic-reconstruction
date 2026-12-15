import Arithmetic.Bases.LabelledGirth.RotaGirthLayout
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-! # Ranks seen modulo an arbitrary subspace

The common kernel of the tests need not be spanned by labels. Working
with actual subspaces allows a cut to remove exactly one dimension.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule

variable {α V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T U : Submodule K V} {S R : Set α} {v : α → V}

def hull (K : Type*) [DivisionRing K] [Module K V] (v : α → V) (S : Set α) :
    Submodule K V := span K (v '' S)

omit [FiniteDimensional K V] in
lemma hull_mem {x : α} (hx : x ∈ S) : v x ∈ hull K v S :=
  subset_span (mem_image_of_mem v hx)

omit [FiniteDimensional K V] in
lemma hull_le (h : ∀ x ∈ S, v x ∈ T) : hull K v S ≤ T := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

omit [FiniteDimensional K V] in
lemma hull_mono (v : α → V) (h : S ⊆ R) : hull K v S ≤ hull K v R :=
  span_mono (image_mono h)

@[simp] lemma hull_empty (K : Type*) [DivisionRing K] [Module K V] (v : α → V) :
    hull K v ∅ = ⊥ := by simp [hull]

lemma hull_insert (K : Type*) [DivisionRing K] [Module K V] (v : α → V) (S : Set α)
    (x : α) : hull K v (insert x S) = hull K v S ⊔ span K {v x} := by
  simp only [hull, image_insert_eq, span_insert, sup_comm]

def dimAt (v : α → V) (T : Submodule K V) (S : Set α) : ℕ :=
  finrank K (T ⊔ hull K v S : Submodule K V)

lemma plus_one (T : Submodule K V) {x : V} (hx : x ∉ T) :
    finrank K (T ⊔ span K {x} : Submodule K V) = finrank K T + 1 := by
  have hn : x ≠ 0 := by intro he; exact hx (he.symm ▸ T.zero_mem)
  have hd := (Submodule.disjoint_span_singleton.mpr fun h ↦ (hx h).elim).eq_bot
  have h := T.finrank_sup_add_finrank_inf_eq (span K {x})
  rw [hd,finrank_bot,finrank_span_singleton hn, Nat.add_zero] at h
  exact h

lemma dimAt_insert (h : v x ∉ T ⊔ hull K v S) :
    dimAt v T (insert x S) = dimAt v T S + 1 := by
  unfold dimAt
  rw [hull_insert, ← sup_assoc]
  exact plus_one _ h

omit [FiniteDimensional K V] in
lemma dimAt_eq (h : v x ∈ T ⊔ hull K v S) :
    dimAt v T (insert x S) = dimAt v T S := by
  unfold dimAt
  rw [hull_insert, ← sup_assoc, sup_eq_left.mpr (span_le.mpr (singleton_subset_iff.mpr h))]

lemma dimAt_mono (h : S ⊆ R) : dimAt v T S ≤ dimAt v T R := by
  unfold dimAt
  apply Submodule.finrank_mono
  exact sup_le_sup (le_refl T) (hull_mono (K:=K) v h)

set_option maxHeartbeats 700000 in
lemma dimAt_join [Fintype α] (v : α → V) (T : Submodule K V) (S R : Set α) :
    dimAt v T (S ∪ R) ≤ dimAt v T S + R.ncard := by
  induction R, Set.toFinite R using Set.Finite.induction_on with
  | empty => simp
  | @insert x s hx hs ih =>
    rw [union_insert,ncard_insert_of_notMem hx]
    by_cases hv : v x ∈ T ⊔ hull K v (S ∪ s)
    · rw [dimAt_eq hv]; omega
    rw [dimAt_insert hv]; omega

lemma dimAt_cap [Fintype α] (v : α → V) (T : Submodule K V) (S : Set α) :
    dimAt v T S ≤ finrank K T + S.ncard := by
  have h := dimAt_join v T ∅ S
  rw [Set.empty_union] at h
  have he : dimAt v T ∅ = finrank K T := by rw [dimAt, hull_empty, sup_bot_eq]
  rw [he] at h
  exact h

/-- A codimension-one cut inside T which retains the part of U already in T. -/
lemma cut (h : ¬ T ≤ U) :
    ∃ W : Submodule K V, W ≤ T ∧ T ⊓ U ≤ W ∧ finrank K W + 1 = finrank K T := by
  suffices hh : ∀ (L : Submodule K V), L < T →
      ∃ W : Submodule K V, W ≤ T ∧ L ≤ W ∧ finrank K W + 1 = finrank K T by
    exact hh _ (inf_lt_left.mpr h)
  intro L hl
  generalize he : finrank K T - finrank K L = k
  induction k generalizing L with
  | zero => have := finrank_lt_finrank_of_lt hl; omega
  | succ k ih =>
    have hh := finrank_lt_finrank_of_lt hl
    by_cases done : finrank K L + 1 = finrank K T
    · exact ⟨L,hl.le,le_rfl,done⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (T : Set V) ⊆ L from hl.not_ge)
    have he' := plus_one L hx'
    have hle : L ⊔ span K {x} ≤ T := sup_le hl.le (span_le.mpr (singleton_subset_iff.mpr hx))
    have hlt : L ⊔ span K {x} < T := lt_of_le_of_ne hle (by
      intro heq
      rw [heq] at he'
      omega)
    obtain ⟨W,hw,hW,hW'⟩ := ih _ hlt (by omega)
    exact ⟨W,hw,le_sup_left.trans hW,hW'⟩

/-- Refining a kernel never lowers the projected rank. -/
lemma gain (v : α → V) (S : Set α) (h : U ≤ T) :
    dimAt v T S + finrank K U ≤ dimAt v U S + finrank K T := by
  have hu := U.finrank_sup_add_finrank_inf_eq (hull K v S)
  have ht := T.finrank_sup_add_finrank_inf_eq (hull K v S)
  have he := finrank_mono (inf_le_inf_right (hull K v S) h)
  unfold dimAt
  omega

end Rota.Girth.River
