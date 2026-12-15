import Arithmetic.Bases.Prefix.DeltaLastPrefix
import Arithmetic.Bases.Prefix.DeltaAvoid

/-!
# Completion with an arbitrary final row

Hall's inequalities follow by applying the aggregate estimate to any
collection of labels forbidden in a common family of columns.
-/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {M : Matroid α} {B X Y : Set α} {n : ℕ} {C : Fin n → Set α}

namespace LastBalanced
variable (h : LastBalanced M C)
include h

lemma finite (hr : M.eRank = ↑n) (i : Fin n) : (C i).Finite := by
  rw [← encard_lt_top_iff,← (h.1 i).1.eRk_eq_encard]
  exact lt_of_le_of_lt ((M.eRk_le_eRank _).trans_eq hr) (ENat.coe_lt_top n)

lemma rank_eq (hr : M.eRank = ↑n) (i : Fin n) :
    M.eRk (C i) = ((C i).ncard : ℕ∞) := by
  rw [(h.1 i).1.eRk_eq_encard,(h.finite hr i).cast_ncard_eq]

lemma rank_succ (hr : M.eRank = ↑n) (i : Fin n) : M.eRk (C i) + 1 = ↑n := by
  rw [h.rank_eq hr,← Nat.cast_succ,Nat.succ_eq_add_one,(h.1 i).2]

lemma rectangle (hr : M.eRank = ↑n) {S : Set α} (hS : M.Indep S)
    {I : Set (Fin n)} (hi : ∀ i ∈ I, S ⊆ M.closure (C i)) :
    S.ncard + I.ncard ≤ n := by
  classical
  have hf : S.Finite := by
    rw [← encard_lt_top_iff,← hS.eRk_eq_encard]
    exact lt_of_le_of_lt ((M.eRk_le_eRank _).trans_eq hr) (ENat.coe_lt_top n)
  let T := (Set.toFinite I).toFinset
  let d (i : Fin n) : ℕ∞ := if i ∈ T then 1 else 0
  have hd : (∑ i, d i) = (I.ncard : ℕ∞) := by
    unfold d
    rw [Finset.sum_ite_mem _ T (fun _ ↦ (1 : ℕ∞)),Finset.univ_inter,Finset.sum_const,
      nsmul_one,ncard_eq_toFinset_card I]
  have hu (i : Fin n) : M.eRk (C i ∪ S) + d i ≤ M.eRk (C i) + 1 := by
    by_cases ht : i ∈ T
    · have hs : C i ∪ S ⊆ M.closure (C i) := union_subset
        (M.subset_closure _ (h.1 i).1.subset_ground) (hi i (Set.Finite.mem_toFinset _ |>.mp ht))
      unfold d
      rw [if_pos ht]
      exact add_le_add_right ((M.eRk_mono hs).trans_eq (M.eRk_closure_eq _)) _
    unfold d
    rw [if_neg ht,add_zero,h.rank_succ hr]
    exact (M.eRk_le_eRank _).trans_eq hr
  have hh : (M.eRk S + ∑ i, M.eRk (C i)) + I.ncard ≤ (∑ i, M.eRk (C i)) + n := by
    rw [← hd]
    refine (add_le_add_right (h.2 S) _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (fun i _ ↦ hu i)).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_one,Finset.card_univ,Fintype.card_fin]
  simp only [hS.eRk_eq_encard,← hf.cast_ncard_eq,h.rank_eq hr,← Nat.cast_sum,← Nat.cast_add,
    ENat.coe_le_coe] at hh
  omega

lemma complete (hr : M.eRank = ↑n) (hY : M.IsBase Y) :
    ∃ y : Fin n → α, BijOn y univ Y ∧ ∀ i, M.IsBase (insert (y i) (C i)) := by
  classical
  have hf : Y.Finite := by
    rw [← encard_lt_top_iff,hY.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  have hc : Y.ncard = n := ENat.coe_inj.mp (by rw [hf.cast_ncard_eq,hY.encard_eq_eRank,hr])
  letI : Finite Y := finite_coe_iff.mpr hf
  let e : Y → α := Subtype.val
  have he : BijOn e univ Y :=
    ⟨fun y _ ↦ y.property,Subtype.val_injective.injOn,fun a ha ↦ ⟨⟨a,ha⟩,mem_univ _,rfl⟩⟩
  have hn : Nat.card Y = n := by rw [← ncard_univ,ncard_of_bijOn he,hc]
  by_cases hy : Nonempty Y
  · letI := hy
    let D (i : Fin n) := e ⁻¹' M.closure (C i)
    have hcard : (univ : Set (Fin n)).ncard = (univ : Set Y).ncard := by
      rw [ncard_univ,ncard_univ,hn,Nat.card_fin]
    have hh : ∀ I ⊆ (univ : Set (Fin n)), ∀ S ⊆ (univ : Set Y),
        (∀ i ∈ I, S ⊆ D i) → S.ncard + I.ncard ≤ (univ : Set Y).ncard := by
      intro I _ S _ hi
      have hsub : e '' S ⊆ Y := by rintro _ ⟨y,_,rfl⟩; exact y.property
      rw [ncard_univ,hn,← ncard_image_of_injective S (show Injective e from Subtype.val_injective)]
      exact h.rectangle hr (hY.indep.subset hsub) (fun i hx ↦ image_subset_iff.mpr (hi i hx))
    obtain ⟨y,hb,hl⟩ := avoid_rectangle hcard hh
    refine ⟨e ∘ y,he.comp hb,?_⟩
    intro i
    have hi : e (y i) ∈ M.E \ M.closure (C i) :=
      ⟨hY.subset_ground (y i).property,hl i (mem_univ _)⟩
    exact ((h.1 i).1.insert_indep_iff.mpr (.inl hi)).isBase_of_eRk_ge ((h.finite hr i).insert _)
      (by rw [Matroid.eRk_insert_eq_add_one hi,h.rank_succ hr,hr])
  have he' : Y = ∅ := eq_empty_of_forall_notMem (fun a ha ↦ hy ⟨⟨a,ha⟩⟩)
  have hn' : n = 0 := hc.symm.trans (by rw [he',ncard_empty])
  subst hn'
  refine ⟨Fin.elim0,⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,?_⟩,fun i ↦ Fin.elim0 i⟩
  exact fun a ha ↦ (hy ⟨⟨a,ha⟩⟩).elim

end LastBalanced

/-- Fix the first n−1 rows once. Every final basis has a compatible
    permutation, even if it was not part of the initial input. -/
theorem last_prefix (hr : M.eRank = ↑n) (hn : n = 2 ∨ 4 ≤ n)
    (hB : M.IsBase B) (hX : M.IsBase X) :
    ∃ (P : Fin (n-2) → Fin n → α) (x : Fin n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn x univ X ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin n → α, BijOn y univ Y ∧
        ∀ i, M.IsBase (insert (y i) (lastSet P x i)) := by
  obtain ⟨P,x,hp,hx,h⟩ := universal_last hr hn hB hX
  exact ⟨P,x,hp,hx,fun _ ↦ h.complete hr⟩

end Rota.Delta
