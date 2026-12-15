import Arithmetic.Bases.Exchanges.RotaRouteSpec
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds

/-!
# Distinct points in a labelled layout

The map `p` sends occurrences to underlying points. A column is clean
when it has no two occurrences of the same point.
-/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

def seen (p : α → β) (X : ι → ι → α) (j : ι) : Set β :=
  Set.range (fun i ↦ p (X i j))

def Clean (p : α → β) (X : ι → ι → α) : Prop :=
  ∀ j, Function.Injective (fun i ↦ p (X i j))

lemma in_seen (p : α → β) (X : ι → ι → α) (i j : ι) : p (X i j) ∈ seen p X j :=
  ⟨i,rfl⟩

lemma seen_eq (p : α → β) (X : ι → ι → α) (j : ι) : seen p X j = p '' col X j := by
  rw [col,← Set.range_comp]
  rfl

lemma Clean.injOn (h : Clean p X) (j : ι) : Set.InjOn p (col X j) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
  exact congrArg (fun i ↦ X i j) (h j he)

lemma Clean.same (h : Clean p X) (he : ∀ k, Y k j = X k j) :
    Function.Injective (fun k ↦ p (Y k j)) := by
  simp_rw [he]
  exact h j

lemma Clean.replace (h : Clean p X) (he : ∀ k, k ≠ i → Y k j = X k j)
    (ho : p (Y i j) ∉ seen p X j) :
    Function.Injective (fun k ↦ p (Y k j)) := by
  intro a b hab
  change p (Y a j) = p (Y b j) at hab
  by_cases ha : a = i
  · subst a
    by_contra hn
    exact ho ⟨b,(congrArg p (he b (Ne.symm hn))).symm.trans hab.symm⟩
  by_cases hb : b = i
  · subst b
    exact (ho ⟨a,(congrArg p (he a ha)).symm.trans hab⟩).elim
  exact h j ((congrArg p (he a ha)).symm.trans (hab.trans (congrArg p (he b hb))))

lemma Clean.turn_clean (h : Clean p X) (ho : p (X i l) ∉ seen p X j)
    (ho' : p (X i j) ∉ seen p X l) : Clean p (turn X i j l) := by
  intro k
  by_cases hj : k = j
  · subst k
    exact h.replace (i := i) (fun _ h ↦ turn_row h) (by rw [turn_left]; exact ho)
  by_cases hl : k = l
  · subst k
    exact h.replace (i := i) (fun _ h ↦ turn_row h) (by rw [turn_right]; exact ho')
  exact h.same (fun _ ↦ turn_other hj hl)

/-- All marked labels occupy prescribed positions, and the marked
part of each column is independent. -/
structure Guard (M : Matroid α) (P : ι → ι → Prop) (W : Set α)
    (X : ι → ι → α) : Prop where
  fixed : ∀ i j, X i j ∈ W → P i j
  legal : ∀ j, M.Indep (col X j ∩ W)

lemma Guard.update (h : Guard M P W X) (hX : Layout c X) (hY : Layout c Y)
    (hf : fixes X P Y) : Guard M P W Y := by
  have hfix (i j : ι) (hw : Y i j ∈ W) : P i j := by
    obtain ⟨⟨k,l⟩,he⟩ := hX.1.2 (Y i j)
    change X k l = Y i j at he
    have hp := h.fixed k l (he.symm ▸ hw)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hY.1.1 (a₁ := (k,l)) (a₂ := (i,j))
      ((hf k l hp).trans he))
    exact hp
  refine ⟨hfix,fun j ↦ (h.legal j).subset ?_⟩
  rintro _ ⟨⟨i,rfl⟩,hw⟩
  exact ⟨⟨i,(hf _ _ (hfix _ _ hw)).symm⟩,hw⟩

lemma Guard.free (h : Guard M P W X) (hp : ¬ P i j) : X i j ∉ W :=
  fun hw ↦ hp (h.fixed _ _ hw)

lemma Guard.empty (M : Matroid α) (P : ι → ι → Prop) (X : ι → ι → α) :
    Guard M P ∅ X := ⟨fun _ _ h ↦ h.elim,fun _ ↦ by simp⟩

lemma Guard.of_prescribed (hX : Layout c X)
    (hW : W ⊆ {x | ∃ i j, P i j ∧ X i j = x})
    (hf : ∀ j, M.Indep {x | ∃ i, P i j ∧ X i j = x}) : Guard M P W X := by
  have hp (i j : ι) (hw : X i j ∈ W) : P i j := by
    obtain ⟨k,l,h,he⟩ := hW hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hX.1.1 (a₁ := (k,l)) (a₂ := (i,j)) he)
    exact h
  refine ⟨hp,fun j ↦ (hf j).subset ?_⟩
  rintro _ ⟨⟨i,rfl⟩,hw⟩
  exact ⟨i,hp _ _ hw,rfl⟩

variable [Fintype α] [Fintype ι]

structure Data (M : Matroid α) (c : α → ι) (p : α → β)
    (P : ι → ι → Prop) (n d μ : ℕ) (W : Set α := ∅) : Prop where
  pos : 0 < d
  huge : 100000000*d ≤ n
  low : 5*μ ≤ n
  rows : Fintype.card ι = n
  labels : Fintype.card α = n^2
  ground : M.E = Set.univ
  rank : rk M Set.univ = n
  mult : ∀ b, {x | p x = b}.ncard ≤ μ
  unique : ∀ x y, c x = c y → p x = p y → x = y
  parallel : ∀ x y, p x = p y → x ∈ M.closure {y}
  high : ∀ A, Set.InjOn p A → M.Indep (A ∩ W) → A.ncard ≤ n-d → M.Indep A
  freeze : ∀ j, {i | P i j}.ncard ≤ 2*d
  rigid : ∀ i, {j | P i j}.ncard ≤ 2*d

structure Optimum (M : Matroid α) (c : α → ι) (p : α → β)
    (X : ι → ι → α) (P : ι → ι → Prop) (Y : ι → ι → α) : Prop where
  layout : Layout c Y
  clean : Clean p Y
  fixed : fixes X P Y
  max : ∀ Z, Layout c Z → Clean p Z → fixes X P Z → score M Z ≤ score M Y

lemma optimum (M : Matroid α) (P : ι → ι → Prop) (hX : Layout c X) (hc : Clean p X) :
    ∃ Y, Optimum M c p X P Y := by
  let s := Finset.univ.filter (fun Y ↦ Layout c Y ∧ Clean p Y ∧ fixes X P Y)
  have h : X ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX,hc,fun _ _ _ ↦ rfl⟩
  obtain ⟨Y,hy,hmax⟩ := Finset.exists_max_image s (score M) ⟨X,h⟩
  obtain ⟨ha,hb,hf⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨Y,ha,hb,hf,fun Z hz hc hf ↦ hmax Z (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hz,hc,hf⟩)⟩

namespace Data

variable (h : Data M c p P n d μ W)
include h

lemma size : Size n d 1000 d :=
  ⟨h.pos,le_rfl,by have := h.huge; omega,by have := h.huge; omega⟩

lemma large : 100000000 ≤ n := by have := h.huge; have := h.pos; omega

lemma every (x : α) : x ∈ M.E := by rw [h.ground]; exact Set.mem_univ _

lemma marked_card (hX : Layout c X) (hw : Guard M P W X) : W.ncard ≤ 2*d*n := by
  refine le_trans (column_budget hX h.rows W ∅ (s := 2*d) ?_) (by simp)
  intro k _
  exact (Set.ncard_le_ncard (fun _ hi ↦ hw.fixed _ _ hi)).trans (h.freeze k)

lemma row_inj (hX : Layout c X) (i : ι) :
    Function.Injective (fun j ↦ p (X i j)) := by
  intro a b he
  have he' := h.unique _ _ ((hX.2 i a).trans (hX.2 i b).symm) he
  exact congrArg Prod.snd (hX.1.1 (a₁ := (i,a)) (a₂ := (i,b)) he')

lemma closure_alias (he : p x = p y) (hy : y ∈ H) : x ∈ M.closure H :=
  M.closure_mono (Set.singleton_subset_iff.mpr hy) (h.parallel _ _ he)

lemma closure_sub {A B : Set α} (he : p '' A ⊆ p '' B) : M.closure A ⊆ M.closure B := by
  rw [← M.closure_closure B]
  apply M.closure_mono
  intro x hx
  obtain ⟨y,hy,hp⟩ := he ⟨x,hx,rfl⟩
  exact h.closure_alias hp.symm hy

lemma not_seen (ho : x ∉ M.closure (col X j)) : p x ∉ seen p X j := by
  rintro ⟨k,hk⟩
  exact ho (h.closure_alias hk.symm (mem_col _ _ _))

lemma outside_ne (hi : i ∈ outside M Q X j k) : j ≠ k := by
  rintro rfl
  exact h.not_seen hi.2.1 (in_seen _ _ _ _)

end Data

end Rota.Girth.Route
