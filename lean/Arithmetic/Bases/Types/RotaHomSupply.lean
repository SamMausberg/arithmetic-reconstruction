import Arithmetic.Bases.Types.RotaHomMatching
import Arithmetic.Bases.LabelledGirth.RotaGirthRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing disjoint rainbow bases from a common supply

Output columns may ask for bases of different matroids on the same
set of labels. Their grounds may differ. A label can be used only once
in the packing, and a colour can be used only once in each column.
-/

noncomputable section
namespace Rota.Hall
open Girth Matroid Set
open scoped Classical
variable {α ι σ : Type*} [Fintype α] [Fintype ι]

abbrev Flats (M : ι → Matroid α) := (j : ι) → {F : Set α // Closed (M j) F}

def chosen (S : Finset (α × ι)) (j : ι) : Set α := {x | (x,j) ∈ S}

def grade (M : ι → Matroid α) (F : Flats M) := ∑ j, rk (M j) (F j).val

omit [Fintype α] [Fintype ι] in
private lemma flat_sub {M : Matroid α} {X : Set α} (h : Closed M X) : X ⊆ M.E := by
  have hs := M.closure_subset_ground X
  rwa [h] at hs

omit [Fintype ι] in
private lemma flat_lt {M : Matroid α} {X Y : Set α} (hx : Closed M X)
    (hy : Closed M Y) (hlt : X ⊂ Y) : rk M X < rk M Y := by
  obtain ⟨z,hzy,hzx⟩ := Set.exists_of_ssubset hlt
  have he : z ∈ M.E \ M.closure X := ⟨flat_sub hy hzy, by rwa [hx]⟩
  have hs : insert z X ⊆ Y := Set.insert_subset hzy hlt.1
  have h := rk_mono M hs
  rwa [rk_insert_of_notMem he] at h

private lemma grade_lt (M : ι → Matroid α) : StrictMono (grade M) := by
  intro F G h
  apply Finset.sum_lt_sum (fun j _ => rk_mono (M j) (show (F j).val ⊆ (G j).val from h.le j))
  have hne : ¬ ∀ j, G j ≤ F j := h.not_ge
  obtain ⟨j,hj⟩ := not_forall.mp hne
  exact ⟨j,Finset.mem_univ _,flat_lt (F j).property (G j).property ⟨h.le j,hj⟩⟩

def tests (M : ι → Matroid α) : Test (α × ι) (Flats M) where
  base := fun j => ⟨(M j).closure ∅, closed_closure _ _⟩
  least := by
    intro F j
    have h := (M j).closure_mono (Set.empty_subset (F j).val)
    rw [(F j).property] at h
    exact h
  level := grade M
  strict := grade_lt M
  contains := fun F e => e.1 ∈ (M e.2).E → e.1 ∈ (F e.2).val
  hull := fun S j => ⟨(M j).closure (chosen S j ∩ (M j).E),closed_closure _ _⟩
  grows := fun _ _ h j => (M j).closure_mono (fun _ hx => ⟨h hx.1,hx.2⟩)
  includes := fun _ e h he => (M e.2).subset_closure _ inter_subset_right ⟨h,he⟩
  mono := fun _ _ h e he hx => h e.2 (he hx)

def topFlats (M : ι → Matroid α) : Flats M := fun j => ⟨(M j).E,(M j).closure_ground⟩

omit [Fintype α] [Fintype ι] in
lemma top_bound (M : ι → Matroid α) (F : Flats M) : F ≤ topFlats M :=
  fun j => flat_sub (F j).property

private lemma gap_sum (M : ι → Matroid α) (F : Flats M) :
    grade M (topFlats M) - grade M F =
      ∑ j, (rk (M j) (M j).E - rk (M j) (F j).val) := by
  have hl (j : ι) : rk (M j) (F j).val ≤ rk (M j) (M j).E := by
    have hs := (M j).eRk_mono (flat_sub (F j).property)
    exact ENat.toNat_le_toNat hs (rk_finite (M j) _)
  exact (Finset.sum_tsub_distrib Finset.univ (fun j _ => hl j)).symm

private lemma exterior_count (M : ι → Matroid α) (F : Flats M) :
    (Finset.univ.filter (fun x => ¬ (tests M).contains F x)).card =
      ∑ j, ((M j).E \ (F j).val).ncard := by
  let U := Finset.univ.filter (fun x => ¬ (tests M).contains F x)
  rw [← Set.ncard_coe_finset,Regular.count_all _ Prod.snd]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : Regular.part (↑U : Set (α × ι)) Prod.snd j =
      (fun x => (x,j)) '' ((M j).E \ (F j).val) := by
    ext ⟨x,k⟩
    simp only [Regular.part,Set.mem_setOf_eq,U,Finset.mem_coe,Finset.mem_filter,
      Finset.mem_univ,true_and,tests,Set.mem_image,Set.mem_diff,Prod.mk.injEq]
    by_cases hj : k = j
    · subst j; simp
    · simp [hj,Ne.symm hj]
  exact (congrArg Set.ncard he).trans
    (ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h))

def Packing (M : ι → Matroid α) (c : α → σ) : Prop :=
  ∃ B : ι → Set α, (∀ j, (M j).IsBase (B j)) ∧
    (∀ j, InjOn c (B j)) ∧ ∀ j k, j ≠ k → Disjoint (B j) (B k)

private lemma extract (M : ι → Matroid α) (c : α → σ) (S : Finset (α × ι))
    (hs : Safe (Clash Prod.fst (slot c)) S)
    (hg : grade M (topFlats M) ≤ (tests M).level ((tests M).hull S)) :
    Packing M c := by
  have eq : (tests M).hull S = topFlats M := by
    by_contra he
    exact hg.not_gt (grade_lt M (lt_of_le_of_ne (top_bound M _) he))
  have ha (j : ι) : ∃ B ⊆ chosen S j, (M j).IsBase B := by
    obtain ⟨B,hb⟩ := (M j).exists_isBasis (chosen S j ∩ (M j).E) inter_subset_right
    refine ⟨B,hb.subset.trans inter_subset_left,
      Matroid.isBase_iff_indep_closure_eq.mpr ⟨hb.indep,?_⟩⟩
    rw [hb.closure_eq_closure]
    exact congrArg Subtype.val (congrFun eq j)
  choose B hb hbase using ha
  refine ⟨B,hbase,?_,?_⟩
  · intro j x hx y hy he
    have h := hs (x,j) (hb j hx) (y,j) (hb j hy)
      (Or.inr (Prod.ext he rfl))
    exact congrArg Prod.fst h
  · intro j k hjk
    refine Set.disjoint_left.mpr (fun x hx hy => hjk ?_)
    exact congrArg Prod.snd (hs (x,j) (hb j hx) (x,k) (hb k hy) (Or.inl rfl))

/-- The common size parameter m bounds the number of slots and the largest
colour class. In each matroid the supply must cover twice m times every
rank deficit. -/
theorem supply (M : ι → Matroid α) (c : α → σ) (m : ℕ)
    (hi : Fintype.card ι ≤ m) (hc : ∀ u, {x | c x = u}.ncard ≤ m)
    (hd : ∀ j F, (M j).closure F = F →
      2*m*((M j).eRank.toNat - ((M j).eRk F).toNat) ≤ ((M j).E \ F).ncard) :
    Packing M c := by
  by_cases hm : m = 0
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨fun _ => ∅,isEmptyElim,isEmptyElim,isEmptyElim⟩
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨code,hcode⟩ := slot_colouring c hi hc
  have h : (tests M).Enough (Clash Prod.fst (slot c)) 2 (grade M (topFlats M)) := by
    intro F hf
    apply room_of_colouring code hcode
    rw [exterior_count]
    have hl : 2*m*(grade M (topFlats M) - grade M F) ≤
        ∑ j, ((M j).E \ (F j).val).ncard := by
      rw [gap_sum,Finset.mul_sum]
      simp only [rk,Matroid.eRk_ground]
      exact Finset.sum_le_sum (fun j _ => hd j _ (F j).property)
    apply lt_of_lt_of_le _ hl
    have hp : 0 < m := Nat.pos_of_ne_zero hm
    change grade M F < grade M (topFlats M) at hf
    change m*((grade M (topFlats M) - grade M F - 1)*2) < _
    calc
      _ = 2*m*(grade M (topFlats M) - grade M F - 1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨S,hs,hg⟩ := (tests M).select (Clash.ref _ _) (Clash.symm _ _) h
  exact extract M c S hs hg

end Rota.Hall
