import Arithmetic.Bases.LabelledGirth.RotaGirthLocalCount

/-!
# The local obstruction: rank and girth

A redundant entry belongs to the span of its column after deleting it.
A deficient column has fewer than `d` nonredundant entries. In a basis
column, a fixed external label lies on at most `d` of the coordinate
hyperplanes. Both estimates follow from the circuit size hypothesis.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} {M : Matroid α} {c : α → ι} {X : ι → ι → α}
  {P : ι → ι → Prop} {n d a f : ℕ} {i j k : ι}

def col (X : ι → ι → α) (j : ι) : Set α := Set.range fun i ↦ X i j

def rest (X : ι → ι → α) (j i : ι) : Set α := col X j \ {X i j}

def face (M : Matroid α) (X : ι → ι → α) (j i : ι) : Set α := M.closure (rest X j i)

def active (M : Matroid α) (X : ι → ι → α) (j i : ι) : Prop := X i j ∈ face M X j i

def outside (M : Matroid α) (P : ι → ι → Prop) (X : ι → ι → α) (j k : ι) : Set ι :=
  {i | active M X j i ∧ X i k ∉ M.closure (col X j) ∧ ¬ P i j ∧ ¬ P i k}

lemma mem_col (X : ι → ι → α) (i j : ι) : X i j ∈ col X j := ⟨i, rfl⟩

lemma layout_inj (h : Layout c X) (j : ι) : Function.Injective (fun i ↦ X i j) :=
  fun i i' he ↦ congrArg Prod.fst (h.1.1 (a₁ := (i,j)) (a₂ := (i',j)) he)

lemma layout_notMem (h : Layout c X) (hjk : j ≠ k) (i : ι) : X i j ∉ col X k := by
  rintro ⟨l, hl⟩
  exact hjk (congrArg Prod.snd (h.1.1 (a₁ := (i,j)) (a₂ := (l,k)) hl.symm))

lemma rest_sub (X : ι → ι → α) (j i : ι) : rest X j i ⊆ col X j := Set.diff_subset

lemma mem_rest (h : Layout c X) (hik : i ≠ k) (j : ι) : X i j ∈ rest X j k :=
  ⟨mem_col _ _ _, fun he ↦ hik (layout_inj h j he)⟩

lemma col_eq_insert (X : ι → ι → α) (j i : ι) : col X j = insert (X i j) (rest X j i) := by
  ext x
  by_cases he : x = X i j
  · subst x
    simp [mem_col]
  · simp [rest, he]

lemma active_closure (hi : active M X j i) : M.closure (col X j) = face M X j i := by
  have he := col_eq_insert X j i
  exact (congrArg M.closure he).trans (Matroid.closure_insert_eq_of_mem_closure hi)

lemma active_not_base (hi : active M X j i) : ¬ M.IsBase (col X j) :=
  fun hb ↦ hb.indep.notMem_closure_diff_of_mem (mem_col X i j) hi

variable [Fintype α] [Fintype ι]

structure Setup (M : Matroid α) (P : ι → ι → Prop) (n d a f : ℕ) : Prop where
  size : Size n d a f
  rows : Fintype.card ι = n
  ground : M.E = Set.univ
  rank : rk M Set.univ = n
  girth : HighGirth M n d
  freeze : ∀ j, {i | P i j}.ncard ≤ f

lemma eRk_cast (M : Matroid α) (S : Set α) : (rk M S : ℕ∞) = M.eRk S :=
  ENat.coe_toNat (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))

omit [Fintype α] in
lemma rank_mem (hx : x ∈ M.closure S) : rk M (insert x S) = rk M S := by
  unfold rk
  rw [← M.eRk_closure_eq (insert x S), Matroid.closure_insert_eq_of_mem_closure hx,
    M.eRk_closure_eq]

lemma rank_out (hx : x ∈ M.E) (ho : x ∉ M.closure S) : rk M (insert x S) = rk M S + 1 := by
  unfold rk
  rw [Matroid.eRk_insert_eq_add_one ⟨hx, ho⟩, ENat.toNat_add
    (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _))) (by simp)]
  simp

omit [Fintype α] in
lemma Setup.every (h : Setup M P n d a f) (x : α) : x ∈ M.E := by
  rw [h.ground]
  exact Set.mem_univ _

omit [Fintype α] in
lemma Setup.in_span (h : Setup M P n d a f) (X : ι → ι → α) (j i : ι) :
    X i j ∈ M.closure (col X j) :=
  M.mem_closure_of_mem (mem_col _ _ _) (fun x _ ↦ h.every x)

omit [Fintype α] in
lemma Setup.outside_ne (h : Setup M P n d a f) {Q : ι → ι → Prop} (hi : i ∈ outside M Q X j k) :
    j ≠ k := by
  rintro rfl
  exact hi.2.1 (h.in_span X _ _)

lemma Setup.rank_lt (h : Setup M P n d a f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : rk M (col X j) < n := by
  have hcard : (col X j).ncard = n := by
    rw [col, Set.ncard_range_of_injective (layout_inj hX j), Nat.card_eq_fintype_card, h.rows]
  have hc : (n : ℕ∞) = (col X j).encard := by
    rw [← hcard]; exact (Set.toFinite _).cast_ncard_eq
  by_contra! hge
  have hle : (n : ℕ∞) ≤ M.eRk (col X j) := by rw [← eRk_cast]; exact_mod_cast hge
  have hind : M.Indep (col X j) := by
    apply (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
    exact le_antisymm (M.eRk_le_encard _) (hc ▸ hle)
  apply hB
  apply hind.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def, h.ground, ← eRk_cast, h.rank]
  exact hle

lemma Setup.deficient (h : Setup M P n d a f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : M.Dep (col X j) := by
  have hn := h.rank_lt hX hB
  apply (Matroid.eRk_lt_encard_iff_dep_of_finite (Set.toFinite _) (fun x _ ↦ h.every x)).mp
  rw [← eRk_cast, ← (Set.toFinite (col X j)).cast_ncard_eq, ENat.coe_lt_coe,
    col, Set.ncard_range_of_injective (layout_inj hX j), Nat.card_eq_fintype_card, h.rows]
  exact hn

lemma Setup.inactive (h : Setup M P n d a f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : {i | ¬ active M X j i}.ncard < d := by
  obtain ⟨C, hC, hc⟩ := (h.deficient hX hB).exists_isCircuit_subset
  have hg : n - d < C.ncard := lt_of_not_ge (fun he ↦ hc.not_indep (h.girth C he))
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
lemma Setup.omissions (h : Setup M P n d a f)
    (hB : M.IsBase (col X j)) {x : α} (hx : x ∉ col X j) :
    {i | x ∈ face M X j i}.ncard ≤ d := by
  let S := {i | x ∈ face M X j i}
  let C := M.fundCircuit x (col X j)
  have hc := hB.fundCircuit_isCircuit (h.every x) hx
  have hg : n - d < C.ncard := lt_of_not_ge (fun he ↦ hc.not_indep (h.girth C he))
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

end Rota.Girth.Pivot
