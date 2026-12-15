import Arithmetic.Bases.Layers.DeltaLayerTwo

/-!
# A common independent set

A single arrangement accepts every final basis when simplification after
contracting the common set is uniform. The final basis need not contain
the common set.
-/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable [Fintype ι] {C : Set α}

lemma one_prefix (hu : U ⊆ M.E \ M.closure ∅) (hU : UniformOver M ∅ U (dim M M.E))
    (hW : Narrow (dim M M.E) (point M ∅ '' (U ∩ ⋃ i, B i)).ncard ∨
      M.E \ M.closure ∅ ⊆ U)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (he : ∀ i, B i ⊆ U) :
    Universal M B (dim M M.E) := by
  let F := fun k : ℕ ↦ if k = 0 then (∅ : Set α) else M.E
  let R := fun _ : Fin 1 ↦ dim M M.E
  have h : Chain M F R := by
    refine ⟨?_,dim_empty M,by simp [F],fun _ ↦ by unfold R; omega,?_⟩
    · intro i j hij
      unfold F
      split
      · exact empty_subset _
      rw [if_neg (show j ≠ 0 by omega)]
    intro t
    simp [F,R,dim_empty]
  have hw (t : Fin 1) : U ⊆ activeLayer M F t := by
    simpa [activeLayer,F,show t.val = 0 by omega] using hu
  have hm (t : Fin 1) : UniformOver M (F t.val) U (R t) := by
    simpa [F,R,show t.val = 0 by omega] using hU
  have ha (i : ι) : Adapted M F 1 (⋃ _ : Fin 1, U) (B i) := by
    refine ⟨hb i,fun _ hx ↦ mem_iUnion.mpr ⟨0,he i hx⟩,?_⟩
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · simp [F,dim_empty]
    simp [F,inter_eq_self_of_subset_left (hb i).subset_ground,dim_base (hb i)]
  refine h.general (W:=fun _ ↦ U) hw (fun t ↦ .inr (hm t)) hn ha ?_
  intro t
  rcases hW with hh|hh
  · left
    simpa [R,F,show t.val = 0 by omega] using hh
  right
  refine ⟨?_,.inl (by omega)⟩
  simpa [activeLayer,F,show t.val = 0 by omega] using hh

/-- The residual simplification may be required to be uniform just on the
known points when there are few residual classes. -/
theorem common_restricted (hc : M.Indep C) (hu : U ⊆ M.E \ M.closure C)
    (hU : UniformOver M C U (dim M M.E - C.ncard))
    (hW : Narrow (dim M M.E - C.ncard)
      (point M C '' (U ∩ ⋃ i, B i)).ncard ∨ M.E \ M.closure C ⊆ U)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, C ⊆ B i) (he : ∀ i, B i \ C ⊆ U) :
    Universal M B (dim M M.E) := by
  rcases C.eq_empty_or_nonempty with rfl|hn'
  · simp only [ncard_empty,Nat.sub_zero,diff_empty] at hU hW he
    exact one_prefix hu hU hW hn hb he
  have hle : C.ncard ≤ dim M M.E := (dim_indep hc).symm.le.trans (dim_max _ _)
  rcases hle.eq_or_lt with hh|hh
  · refine one_prefix (nonloops hc) (UniformOver.indep hc hh.le) ?_ hn hb ?_
    · exact .inl (.inr (.inl ((class_count_le M hc.finite _ _).trans
        (hh.le.trans (Nat.le_succ _)))))
    intro i
    exact (eq_of_subset_of_ncard_le (hs i)
      ((dim_base (hb i)).trans hh.symm).le (hb i).finite).symm.subset
  have hq : point M (M.closure C) '' (U ∩ ⋃ i, B i) = point M C '' (U ∩ ⋃ i, B i) :=
    image_congr (fun _ hx ↦ point_closure hc.subset_ground (hu hx.1).1)
  exact two_prefix hc ((ncard_pos hc.finite).mpr hn') hh hu hU
    (by rw [hq]; exact hW) hn hb hs he

theorem common_prefix (hc : M.Indep C)
    (hU : UniformOver M C (M.E \ M.closure C) (dim M M.E - C.ncard))
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, C ⊆ B i) : Universal M B (dim M M.E) :=
  common_restricted hc Subset.rfl hU (.inr Subset.rfl) hn hb hs
    (fun i _ hx ↦ ⟨(hb i).subset_ground hx.1,outside_closure (hb i).indep (hs i) hx⟩)

/-- A common independent set of corank at most two requires no other
assumption on the matroid. -/
theorem common_two (hc : M.Indep C) (hd : dim M M.E ≤ C.ncard + 2)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, C ⊆ B i) : Universal M B (dim M M.E) := by
  apply common_prefix hc _ hn hb hs
  have hh := dim_max M C
  rw [dim_indep hc] at hh
  exact UniformOver.small hc.subset_ground Subset.rfl Subset.rfl
    (by rw [dim_indep hc]; omega) (by omega)

end Rota.Delta.Layer
