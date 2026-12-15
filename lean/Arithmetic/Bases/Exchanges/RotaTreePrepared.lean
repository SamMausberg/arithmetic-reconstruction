import Arithmetic.Bases.Exchanges.RotaTreeData

/-!
# Columns with prescribed independent entries

Short circuits may occur anywhere in the ground set. We prescribe all
their labels, and require that the prescribed part of each column is
independent. Every circuit inside a column is then long. A fundamental
circuit of a basis column is also long if its new label is free to move.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι} {X Y : ι → ι → α}
  {P : ι → ι → Prop} {n d : ℕ} {i j k : ι}

def prescribed (X : ι → ι → α) (P : ι → ι → Prop) : Set α :=
  {x | ∃ i j, P i j ∧ X i j = x}

lemma prescribed_iff (hX : Layout c X) : X i j ∈ prescribed X P ↔ P i j := by
  refine ⟨?_, fun hp ↦ ⟨i,j,hp,rfl⟩⟩
  rintro ⟨l,k,hp,he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hX.1.1 (a₁ := (l,k)) (a₂ := (i,j)) he)
  exact hp

variable [Fintype ι]

structure Prepared (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop) (n d : ℕ) : Prop where
  size : Size n d 1000 (2*d)
  rows : Fintype.card ι = n
  ground : M.E = Set.univ
  rank : rk M Set.univ = n
  freeze : ∀ j, {i | P i j}.ncard ≤ 2*d
  legal : ∀ j, M.Indep {x | ∃ i, P i j ∧ X i j = x}
  small : ∀ C, M.IsCircuit C → C.ncard ≤ n - d → C ⊆ prescribed X P

namespace Prepared

variable (h : Prepared M X P n d)
include h

lemma update (hf : fixes X P Y) : Prepared M Y P n d := by
  refine ⟨h.size,h.rows,h.ground,h.rank,h.freeze,?_,?_⟩
  · intro j
    apply (h.legal j).subset
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,(hf _ _ hi).symm⟩
  · intro C hc hs x hx
    obtain ⟨i,j,hp,rfl⟩ := h.small C hc hs hx
    exact ⟨i,j,hp,hf _ _ hp⟩

lemma big_n : 100000 ≤ n := by
  have := h.size.dpos
  have := h.size.nbig
  omega

lemma every (x : α) : x ∈ M.E := by rw [h.ground]; exact Set.mem_univ _

lemma outside_ne {Q : ι → ι → Prop} (hi : i ∈ outside M Q Y j k) : j ≠ k := by
  rintro rfl
  exact hi.2.1 (M.mem_closure_of_mem (mem_col _ _ _) fun x _ ↦ h.every x)

lemma prescribed_card (hX : Layout c X) : (prescribed X P).ncard ≤ 2*d*n := by
  refine le_trans (column_budget hX h.rows (prescribed X P) ∅ (s := 2*d) ?_) (by simp)
  intro k _
  simpa only [prescribed_iff hX] using h.freeze k

variable [Fintype α]

lemma deficient (hX : Layout c X) (hB : ¬ M.IsBase (col X j)) : M.Dep (col X j) := by
  apply (Matroid.not_indep_iff (fun x _ ↦ h.every x)).mp
  intro hi
  apply hB
  apply hi.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def,h.ground,← eRk_cast,h.rank,hi.eRk_eq_encard,
    ← (Set.toFinite (col X j)).cast_ncard_eq,col,
    Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,h.rows]

lemma inactive (hX : Layout c X) (hB : ¬ M.IsBase (col X j)) :
    {i | ¬ active M X j i}.ncard < d := by
  obtain ⟨C, hC, hc⟩ := (h.deficient hX hB).exists_isCircuit_subset
  have hg : n - d < C.ncard := by
    by_contra! hs
    apply hc.not_indep
    apply (h.legal j).subset
    intro x hx
    obtain ⟨i,rfl⟩ := hC hx
    exact ⟨i,(prescribed_iff hX).mp (h.small _ hc hs hx),rfl⟩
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
lemma omissions (hB : M.IsBase (col X j)) {x : α}
    (hx : x ∉ col X j) (hfree : x ∉ prescribed X P) :
    {i | x ∈ face M X j i}.ncard ≤ d := by
  let S := {i | x ∈ face M X j i}
  let C := M.fundCircuit x (col X j)
  have hc := hB.fundCircuit_isCircuit (h.every x) hx
  have hg : n - d < C.ncard := lt_of_not_ge
    (fun he ↦ hfree (h.small C hc he (M.mem_fundCircuit _ _)))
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

omit h in
private lemma incidence (R : ι → Set α) (T : Set ι) (h : ∀ x, {i | x ∈ R i}.ncard ≤ d)
    (hs : ∀ i ∈ T, n^2 ≤ 9*(R i).ncard) :
    T.ncard * n^2 ≤ 9 * (Fintype.card α * d) := by
  have hg : ∑ i, (R i).ncard ≤ Fintype.card α * d := by
    simp_rw [count_sum (R _)]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : α, d := Finset.sum_le_sum fun x _ ↦ by
        simpa only [count_sum {i | x ∈ R i}, mem_setOf_eq] using h x
      _ = _ := by simp
  rw [← sum_if_mem T]
  refine le_trans ?_ (Nat.mul_le_mul_left 9 hg)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact hs _ ‹_›
  · exact Nat.zero_le _

lemma nonflex_count (he : Fintype.card α = n ^ 2)
    (hX : Layout c X) (j : ι) : {i | ¬ flex M X n j i}.ncard ≤ 9 * d := by
  by_cases hb : M.IsBase (col X j)
  · let U := col X j ∪ prescribed X P
    let R (i : ι) := face M X j i \ U
    let T := {i | ¬ flex M X n j i}
    have hR (x : α) : {i | x ∈ R i}.ncard ≤ d := by
      by_cases hx : x ∈ U
      · simp [R,hx]
      exact (Set.ncard_le_ncard (fun _ hi ↦ hi.1)).trans
        (h.omissions hb (fun hc ↦ hx (Or.inl hc)) (fun hp ↦ hx (Or.inr hp)))
    have hs (i : ι) (hi : i ∈ T) : n^2 ≤ 9*(R i).ncard := by
      have h₁ : n^2 ≤ 8 * (face M X j i).ncard :=
        le_of_not_gt fun hh ↦ hi (Or.inr hh)
      have h₂ : face M X j i ⊆ R i ∪ U := by
        intro x hx
        by_cases hx' : x ∈ U
        · exact Or.inr hx'
        exact Or.inl ⟨hx,hx'⟩
      have h₃ := (Set.ncard_le_ncard h₂).trans (Set.ncard_union_le _ _)
      have hu : U.ncard ≤ n + 2*d*n := by
        refine union_bound ?_ (h.prescribed_card hX)
        rw [col,Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,h.rows]
      have h₄ : 72*(n + 2*d*n) ≤ n^2 := by
        rw [show n + 2*d*n = (1 + 2*d)*n by ring,← Nat.mul_assoc,sq]
        exact Nat.mul_le_mul_right _ (by have := h.size.nbig; have := h.big_n; omega)
      omega
    have hc := incidence R T hR hs
    rw [he, Nat.mul_comm (n^2), ← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (pow_pos h.size.npos _)
  · have hsub : {i | ¬ flex M X n j i} ⊆ {i | ¬ active M X j i} :=
      fun _ hi ha ↦ hi (Or.inl ha)
    exact ((Set.ncard_le_ncard hsub).trans (h.inactive hX hb).le).trans (by omega)

end Prepared
end Rota.Girth.Pivot
