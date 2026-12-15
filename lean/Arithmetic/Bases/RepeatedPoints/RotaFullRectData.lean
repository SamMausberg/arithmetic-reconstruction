import Arithmetic.Bases.Exchanges.RotaRouteSupport
import Arithmetic.Bases.Exchanges.RotaRouteDistinct

/-!
# Routing inside a rectangle of a square layout

Only rows in A and columns in C move. The set Δ contains the occurrence
labels that remain within this rectangle. Repetitions are controlled
locally in C and arbitrary numbers of other cells may be frozen.
-/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

def thin (Δ H : Set α) : Prop := 4*(Δ ∩ H).ncard < Δ.ncard

def flexible (M : Matroid α) (X : ι → ι → α) (Δ : Set α) (j i : ι) : Prop :=
  active M X j i ∨ thin Δ (face M X j i)

def marked (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop)
    (Δ : Set α) (j : ι) (o : Option ι) : Prop :=
  request M X P j o ∧ ¬ thin Δ (screen M X j o)

structure Room (M : Matroid α) (c : α → ι) (p : α → β)
    (P : ι → ι → Prop) (B : ι → ι → α) (Δ : Set α) (A C : Set ι) (n d b : ℕ) : Prop where
  pos : 0 < d
  many : 10^9*d ≤ A.ncard
  few : 10^5*A.ncard ≤ b
  rows : Fintype.card ι = n
  cols : C.ncard = b
  mass : Δ.ncard = A.ncard*b
  subset : A ⊆ C
  ground : M.E = Set.univ
  rank : rk M Set.univ = n
  parallel : ∀ x y, p x = p y → x ∈ M.closure {y}
  high : ∀ D, Set.InjOn p D → D.ncard ≤ n-d → M.Indep D
  free : ∀ i j, ¬ P i j ↔ i ∈ A ∧ j ∈ C
  layout : Layout c B
  static : ∀ j, Set.InjOn (fun i ↦ p (B i j)) {i | P i j}
  dummy : ∀ j ∉ C, M.IsBase (col B j)
  live : ∀ {X}, Layout c X → fixes B P X → ∀ i j, X i j ∈ Δ ↔ i ∈ A ∧ j ∈ C
  inj : ∀ {X}, Layout c X → fixes B P X → ∀ i ∈ A, Set.InjOn (fun j ↦ p (X i j)) C
  clash : ∀ {X}, Layout c X → fixes B P X → ∀ i ∈ A, ∀ j ∈ C,
    {l ∈ C | p (X i j) ∈ seen p X l}.ncard ≤ b/100
  hit : ∀ {X}, Layout c X → fixes B P X → ∀ i ∈ A, ∀ j ∈ C,
    {l ∈ C | p (X i l) ∈ seen p X j}.ncard ≤ b/100
  supply : ∀ j ∈ C, ∀ H, (∀ i, P i j → B i j ∈ H) →
    10^8*b*min (10*d) (n - rk M H) ≤ (Δ \ H).ncard

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

omit [Fintype α] in
lemma large : 100000000 ≤ b := by
  have := h.many
  have := h.few
  have := h.pos
  omega

omit [Fintype α] in
lemma apos : 0 < A.ncard := by
  have := h.many
  have := h.pos
  omega

omit [Fintype α] in
lemma live_pos : 0 < Δ.ncard := by
  rw [h.mass]
  exact Nat.mul_pos h.apos (by have := h.large; omega)

omit [Fintype α] in
lemma interior (hf : fixes B P X) (hd : ¬ M.IsBase (col X j)) : j ∈ C := by
  by_contra hj
  have he : ∀ i, X i j = B i j :=
    fun i ↦ hf i j (by_contradiction fun hp ↦ hj ((h.free i j).mp hp).2)
  exact hd (by rw [same_col he]; exact h.dummy j hj)

omit [Fintype α] in
lemma marked_mem (hf : fixes B P X) (hm : marked M X P Δ j o) : j ∈ C := by
  cases o with
  | none => exact h.interior hf hm.1
  | some i => exact ((h.free i j).mp hm.1.1).2

omit [Fintype α] in
lemma every (x : α) : x ∈ M.E := by rw [h.ground]; exact Set.mem_univ _

omit [Fintype α] in
lemma closure_alias (he : p x = p y) (hy : y ∈ H) : x ∈ M.closure H :=
  M.closure_mono (Set.singleton_subset_iff.mpr hy) (h.parallel _ _ he)

omit [Fintype α] in
lemma closure_sub {A B : Set α} (he : p '' A ⊆ p '' B) : M.closure A ⊆ M.closure B := by
  rw [← M.closure_closure B]
  apply M.closure_mono
  intro x hx
  obtain ⟨y,hy,hp⟩ := he ⟨x,hx,rfl⟩
  exact h.closure_alias hp.symm hy

omit [Fintype α] in
lemma not_seen (ho : x ∉ M.closure (col X j)) : p x ∉ seen p X j := by
  rintro ⟨k,hk⟩
  exact ho (h.closure_alias hk.symm (mem_col _ _ _))

omit [Fintype α] in
lemma outside_ne (hi : i ∈ outside M Q X j k) : j ≠ k := by
  rintro rfl
  exact h.not_seen hi.2.1 (in_seen _ _ _ _)

lemma deficient (hX : Layout c X) (hB : ¬ M.IsBase (col X j)) : M.Dep (col X j) := by
  apply (Matroid.not_indep_iff (fun x _ ↦ h.every x)).mp
  intro hi
  apply hB
  apply hi.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def,h.ground,← eRk_cast,h.rank,hi.eRk_eq_encard,
    ← (Set.toFinite (col X j)).cast_ncard_eq,col,
    Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,h.rows]

lemma inactive (hX : Layout c X) (hcl : Clean p X) (hB : ¬ M.IsBase (col X j)) :
    {i | ¬ active M X j i}.ncard < d := by
  obtain ⟨C, hC, hc⟩ := (h.deficient hX hB).exists_isCircuit_subset
  have hg : n - d < C.ncard := by
    by_contra! hs
    apply hc.not_indep
    exact h.high C ((hcl.injOn j).mono hC) hs
  let S := {i | ¬ active M X j i}
  have hsub : C ⊆ (fun i ↦ X i j) '' Sᶜ := by
    intro x hx
    obtain ⟨i, rfl⟩ := hC hx
    refine ⟨i, ?_, rfl⟩
    intro hn
    apply hn
    exact M.closure_mono (Set.diff_subset_diff_left hC)
      (hc.mem_closure_diff_singleton_of_mem hx)
  have hl := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  have he := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, h.rows] at he
  change S.ncard < d
  omega

omit [Fintype α] in
lemma omissions (hcl : Clean p X) (hB : M.IsBase (col X j)) {x : α}
    (hfree : p x ∉ seen p X j) :
    {i | x ∈ face M X j i}.ncard ≤ d := by
  let S := {i | x ∈ face M X j i}
  let C := M.fundCircuit x (col X j)
  rw [seen_eq] at hfree
  have hx : x ∉ col X j := fun h ↦ hfree ⟨x,h,rfl⟩
  have hinj := (Set.injOn_insert hx).mpr ⟨hcl.injOn j,hfree⟩
  have hc := hB.fundCircuit_isCircuit (h.every x) hx
  have hg : n - d < C.ncard := lt_of_not_ge
    (fun he ↦ hc.not_indep (h.high C (hinj.mono (M.fundCircuit_subset_insert _ _)) he))
  have hxc : x ∈ M.closure (col X j) := by rw [hB.closure_eq]; exact h.every _
  have hsub : C ⊆ insert x ((fun i ↦ X i j) '' Sᶜ) := by
    intro y hy
    rcases M.fundCircuit_subset_insert x (col X j) hy with hxy | ⟨i,rfl⟩
    · exact Or.inl hxy
    refine Or.inr ⟨i, ?_, rfl⟩
    intro hi
    unfold C at hy
    rw [Matroid.fundCircuit_eq_sInter hxc] at hy
    rcases hy with he | he
    · exact hx (he ▸ mem_col X i j)
    have hz : X i j ∈ rest X j i := Set.sInter_subset_of_mem
      (t := rest X j i) (S := {J | J ⊆ col X j ∧ x ∈ M.closure J})
      ⟨rest_sub _ _ _, hi⟩ he
    exact hz.2 rfl
  have hl := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have him : ((fun i ↦ X i j) '' Sᶜ).ncard ≤ (Sᶜ).ncard := Set.ncard_image_le
  have he := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, h.rows] at he
  change S.ncard ≤ d
  omega

end Room
end Rota.Girth.Rect
