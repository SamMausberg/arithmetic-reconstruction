import Arithmetic.Bases.LabelledGirth.RotaGirthReachBlock

/-!
# Tracking one column across changes to its inactive entries

When an indispensable entry is replaced, a position indispensable after
the change was indispensable before it. Its coordinate span can grow only
outside the previous column span, unless the replacement caused a rank
loss, in which case it cannot grow at all.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
  {X Y : ι → ι → α} {z : α} {i j k : ι}

lemma cross_inter (hM : M.E = Set.univ) {U V : Set α} (hu : U ⊆ V) (hz : z ∉ M.closure V) :
    M.closure (insert z U) ∩ M.closure V ⊆ M.closure U := by
  intro x hx
  by_contra hn
  have he := Matroid.mem_closure_insert hn hx.1
  have hsub : insert x U ⊆ M.closure V :=
    Set.insert_subset hx.2 (hu.trans (M.subset_closure V (by simp [hM])))
  have hh := M.closure_mono hsub he
  rw [M.closure_closure] at hh
  exact hz hh

/-- All entries in column j other than row i are unchanged. -/
def Apart (X Y : ι → ι → α) (j i : ι) : Prop :=
  ∀ k, k ≠ i → Y k j = X k j

lemma Apart.rest_eq (h : Apart X Y j i) (hX : Layout c X) (hY : Layout c Y) :
    rest Y j i = rest X j i :=
  Set.Subset.antisymm (rest_sub_of_eq hX h)
    (rest_sub_of_eq hY (fun k hk ↦ (h k hk).symm))

lemma Apart.col_eq (h : Apart X Y j i) (hX : Layout c X) (hY : Layout c Y) :
    col Y j = insert (Y i j) (rest X j i) := by
  rw [col_eq_insert Y j i, h.rest_eq hX hY]

lemma Apart.span_eq (h : Apart X Y j i) (hX : Layout c X) (hY : Layout c Y)
    (hz : Y i j ∈ face M X j i) :
    M.closure (col Y j) = face M X j i := by
  rw [h.col_eq hX hY]
  exact Matroid.closure_insert_eq_of_mem_closure hz

lemma Apart.span_inter (h : Apart X Y j i) (hM : M.E = Set.univ) (hX : Layout c X) (hY : Layout c Y)
    (hz : Y i j ∉ M.closure (col X j)) :
    M.closure (col Y j) ∩ M.closure (col X j) ⊆ face M X j i := by
  rw [h.col_eq hX hY]
  exact cross_inter hM (rest_sub X j i) hz

lemma Apart.other_face (h : Apart X Y j i) (hX : Layout c X) (hY : Layout c Y)
    (hki : k ≠ i) :
    face M Y j k = M.closure (insert (Y i j) (rest X j i \ {X k j})) := by
  have hne : Y i j ≠ X k j := by
    rw [← h k hki]
    exact fun he ↦ hki (layout_inj hY j he.symm)
  unfold face rest
  rw [h.col_eq hX hY, h k hki, Set.insert_diff_singleton_comm hne]
  rfl

lemma Apart.pull (h : Apart X Y j i) (hX : Layout c X) (hY : Layout c Y)
    (hM : M.E = Set.univ) (hi : ¬ active M X j i) {K : Set α}
    (hc : Y i j ∈ face M X j i ∨
      (Y i j ∉ M.closure (col X j) ∧ K ⊆ M.closure (col X j)))
    (hk : ¬ active M Y j k) :
    ¬ active M X j k ∧ face M Y j k ∩ K ⊆ face M X j k := by
  by_cases he : k = i
  · subst k
    refine ⟨hi, ?_⟩
    unfold face
    rw [h.rest_eq hX hY]
    exact Set.inter_subset_left
  let U := rest X j i \ {X k j}
  have hU : U ⊆ rest X j k := fun _ hx ↦ ⟨(rest_sub _ _ _) hx.1, hx.2⟩
  have hU' : U ⊆ rest X j i := Set.diff_subset
  have heq : insert (X k j) U = rest X j i := by
    ext x
    by_cases hx : x = X k j
    · subst x
      simp [mem_rest hX he]
    simp [U, hx]
  have hko : X k j ∉ M.closure (insert (Y i j) U) := by
    unfold active at hk
    rw [h k he, h.other_face hX hY he] at hk
    exact hk
  have hku : X k j ∉ M.closure U := fun hm ↦ hko (M.closure_mono (Set.subset_insert _ _) hm)
  have hself : Apart X X j i := fun _ _ ↦ rfl
  have hlo : ¬ active M X j k := by
    intro hm
    unfold active at hm
    rw [hself.other_face hX hX he] at hm
    have hr := Matroid.mem_closure_insert hku hm
    rw [heq] at hr
    exact hi hr
  refine ⟨hlo, ?_⟩
  rw [h.other_face hX hY he]
  apply Set.Subset.trans _ (M.closure_mono hU)
  rcases hc with hc | ⟨ho, hK⟩
  · have hy : Y i j ∈ M.closure U := by
      by_contra hn
      have hcl : Y i j ∈ M.closure (insert (X k j) U) := by rw [heq]; exact hc
      exact hko (Matroid.mem_closure_insert hn hcl)
    rw [Matroid.closure_insert_eq_of_mem_closure hy]
    exact Set.inter_subset_left
  exact (Set.inter_subset_inter_right _ hK).trans
    (cross_inter hM (hU'.trans (rest_sub X j i)) ho)

end Rota.Girth.Pivot
