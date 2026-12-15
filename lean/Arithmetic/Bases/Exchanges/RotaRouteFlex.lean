import Arithmetic.Bases.Exchanges.RotaRouteCount

/-! # Long circuits in a clean column and the sparse incidence bound -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

variable [Fintype α] [Fintype ι]
namespace Data

variable (h : Data M c p P n d μ W)
include h

lemma deficient (hX : Layout c X) (hB : ¬ M.IsBase (col X j)) : M.Dep (col X j) := by
  apply (Matroid.not_indep_iff (fun x _ ↦ h.every x)).mp
  intro hi
  apply hB
  apply hi.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def,h.ground,← eRk_cast,h.rank,hi.eRk_eq_encard,
    ← (Set.toFinite (col X j)).cast_ncard_eq,col,
    Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,h.rows]

lemma inactive (hX : Layout c X) (hcl : Clean p X) (hw : Guard M P W X) (hB : ¬ M.IsBase (col X j)) :
    {i | ¬ active M X j i}.ncard < d := by
  obtain ⟨C, hC, hc⟩ := (h.deficient hX hB).exists_isCircuit_subset
  have hg : n - d < C.ncard := by
    by_contra! hs
    apply hc.not_indep
    exact h.high C ((hcl.injOn j).mono hC)
      ((hw.legal j).subset (fun _ hx ↦ ⟨hC hx.1,hx.2⟩)) hs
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

lemma omissions (hcl : Clean p X) (hB : M.IsBase (col X j)) {x : α}
    (hfree : p x ∉ seen p X j) (hxw : x ∉ W) :
    {i | x ∈ face M X j i}.ncard ≤ d := by
  let S := {i | x ∈ face M X j i}
  let C := M.fundCircuit x (col X j)
  rw [seen_eq] at hfree
  have hx : x ∉ col X j := fun h ↦ hfree ⟨x,h,rfl⟩
  have hinj := (Set.injOn_insert hx).mpr ⟨hcl.injOn j,hfree⟩
  have hc := hB.fundCircuit_isCircuit (h.every x) hx
  have hi : M.Indep (C ∩ W) := by
    apply hB.indep.subset
    intro y hy
    exact (M.fundCircuit_subset_insert _ _ hy.1).resolve_left (fun e ↦ hxw (e ▸ hy.2))
  have hg : n - d < C.ncard := lt_of_not_ge
    (fun he ↦ hc.not_indep (h.high C (hinj.mono (M.fundCircuit_subset_insert _ _)) hi he))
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
    (hs : ∀ i ∈ T, n^2 ≤ 21*(R i).ncard) :
    T.ncard * n^2 ≤ 21 * (Fintype.card α * d) := by
  have hg : ∑ i, (R i).ncard ≤ Fintype.card α * d := by
    simp_rw [count_sum (R _)]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : α, d := Finset.sum_le_sum fun x _ ↦ by
        simpa only [count_sum {i | x ∈ R i}, mem_setOf_eq] using h x
      _ = _ := by simp
  rw [← sum_if_mem T]
  refine le_trans ?_ (Nat.mul_le_mul_left 21 hg)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact hs _ ‹_›
  · exact Nat.zero_le _

lemma nonflex_count (hX : Layout c X) (hcl : Clean p X) (hw : Guard M P W X)
    (j : ι) : {i | ¬ Four.flex M X n j i}.ncard ≤ 21 * d := by
  by_cases hb : M.IsBase (col X j)
  · let U := (p ⁻¹' seen p X j) ∪ W
    let R (i : ι) := face M X j i \ U
    let T := {i | ¬ Four.flex M X n j i}
    have hR (x : α) : {i | x ∈ R i}.ncard ≤ d := by
      by_cases hx : x ∈ U
      · simp [R,hx]
      exact (Set.ncard_le_ncard (fun _ hi ↦ hi.1)).trans
        (h.omissions hcl hb (fun he ↦ hx (Or.inl he)) (fun he ↦ hx (Or.inr he)))
    have hs (i : ι) (hi : i ∈ T) : n^2 ≤ 21*(R i).ncard := by
      have h₁ : n^2 ≤ 4 * (face M X j i).ncard :=
        le_of_not_gt fun hh ↦ hi (Or.inr hh)
      have h₂ : face M X j i ⊆ R i ∪ U := by
        intro x hx
        by_cases hx' : x ∈ U
        · exact Or.inr hx'
        exact Or.inl ⟨hx,hx'⟩
      have h₃ := (Set.ncard_le_ncard h₂).trans (Set.ncard_union_le _ _)
      have hu : U.ncard ≤ μ*n + 2*d*n := union_bound (h.seen_mass X j) (h.marked_card hX hw)
      have h₄ : 84*(μ*n + 2*d*n) ≤ 17*n^2 := by
        rw [← Nat.add_mul,← Nat.mul_assoc,sq,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by have := h.low; have := h.huge; omega)
      omega
    have hc := incidence R T hR hs
    rw [h.labels, Nat.mul_comm (n^2), ← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (pow_pos h.size.npos _)
  · have hsub : {i | ¬ Four.flex M X n j i} ⊆ {i | ¬ active M X j i} :=
      fun _ hi ha ↦ hi (Or.inl ha)
    exact ((Set.ncard_le_ncard hsub).trans (h.inactive hX hcl hw hb).le).trans (by omega)

end Data
end Rota.Girth.Route
