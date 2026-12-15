import Arithmetic.Bases.Layers.DeltaLayerFlag
import Arithmetic.Bases.Paving.DeltaPaveSupport

/-! A common independent subset and a uniform simplification after contraction. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {C : Set α}

omit [M.RankFinite] in
lemma outside_closure (hb : M.Indep S) (hc : C ⊆ S) (hx : x ∈ S \ C) :
    x ∉ M.closure C := by
  have hs : C ⊆ S \ {x} :=
    fun _ h ↦ ⟨hc h,fun he ↦ hx.2 ((show _ = x from he) ▸ h)⟩
  exact fun he ↦ hb.notMem_closure_diff_of_mem hx.1 (M.closure_mono hs he)

omit [M.RankFinite] in
lemma inter_closure (hb : M.Indep S) (hc : C ⊆ S) : S ∩ M.closure C = C := by
  refine Subset.antisymm ?_ (subset_inter hc (M.subset_closure _ (hc.trans hb.subset_ground)))
  exact fun _ hx ↦ by_contra fun hh ↦ outside_closure hb hc ⟨hx.1,hh⟩ hx.2

omit [M.RankFinite] in
lemma nonloops (hb : M.Indep S) : S ⊆ M.E \ M.closure ∅ :=
  fun _ hx ↦ ⟨hb.subset_ground hx,outside_closure hb (empty_subset _) ⟨hx,notMem_empty _⟩⟩

def two_levels (M : Matroid α) (C : Set α) (k : ℕ) : Set α :=
  if k = 0 then ∅ else if k = 1 then M.closure C else M.E

def widths (d n : ℕ) (t : Fin 2) := if t.val = 0 then d else n - d

def locals (C U : Set α) (t : Fin 2) := if t.val = 0 then C else U

lemma two_chain (hc : M.Indep C) (hp : 0 < C.ncard) (hl : C.ncard < dim M M.E) :
    Chain M (two_levels M C) (widths C.ncard (dim M M.E)) := by
  refine ⟨?_,dim_empty M,by simp [two_levels],?_,?_⟩
  · intro i j hij
    unfold two_levels
    split
    · exact empty_subset _
    rename_i hi
    rw [if_neg (show j ≠ 0 by omega)]
    split
    · split
      · exact Subset.rfl
      exact M.closure_subset_ground _
    rw [if_neg (show j ≠ 1 by omega)]
  · intro t
    unfold widths
    split <;> omega
  intro t
  rcases (show t.val = 0 ∨ t.val = 1 by omega) with he|he <;>
    simp [two_levels,widths,he,dim_empty,dim_closure,dim_indep hc]
  omega

lemma two_adapt (hb : M.IsBase S) (hc : C ⊆ S) (hu : S \ C ⊆ U) :
    Adapted M (two_levels M C) 2 (⋃ t, locals C U t) S := by
  refine ⟨hb,?_,?_⟩
  · intro x hx
    by_cases hh : x ∈ C
    · exact mem_iUnion.mpr ⟨(0 : Fin 2),hh⟩
    exact mem_iUnion.mpr ⟨(1 : Fin 2),hu ⟨hx,hh⟩⟩
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · simp [two_levels,dim_empty]
  · simp [two_levels,inter_closure hb.indep hc,dim_closure,dim_indep (hb.indep.subset hc)]
  simp [two_levels,inter_eq_self_of_subset_left hb.subset_ground,dim_base hb]

lemma class_count_le (M : Matroid α) {V : Set α} (hf : V.Finite) (X S : Set α) :
    (point M X '' (V ∩ S)).ncard ≤ V.ncard :=
  (ncard_image_le (hf.inter_of_left _)).trans (ncard_le_ncard inter_subset_left hf)

variable [Fintype ι]

lemma two_prefix (hc : M.Indep C) (hp : 0 < C.ncard) (hl : C.ncard < dim M M.E)
    (hu : U ⊆ M.E \ M.closure C)
    (hU : UniformOver M C U (dim M M.E - C.ncard))
    (hW : Narrow (dim M M.E - C.ncard)
      (point M (M.closure C) '' (U ∩ ⋃ i, B i)).ncard ∨ M.E \ M.closure C ⊆ U)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, C ⊆ B i) (he : ∀ i, B i \ C ⊆ U) :
    Universal M B (dim M M.E) := by
  let R := widths C.ncard (dim M M.E)
  let F := two_levels M C
  let W := locals C U
  have h : Chain M F R := two_chain hc hp hl
  have hw (t : Fin 2) : W t ⊆ activeLayer M F t := by
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with ht|ht <;>
      simp [W,locals,activeLayer,F,two_levels,ht]
    · exact fun _ hx ↦ ⟨M.subset_closure _ hc.subset_ground hx,(nonloops hc hx).2⟩
    simpa [W,locals,F,two_levels] using hu
  have hm (t : Fin 2) : UniformOver M (F t.val) (W t) (R t) := by
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with ht|ht <;>
      simp [W,locals,R,widths,F,two_levels,ht]
    · exact UniformOver.indep hc le_rfl
    exact hU.closure hc.subset_ground (hu.trans diff_subset)
  refine h.general hw (fun t ↦ .inr (hm t)) hn
    (fun i ↦ two_adapt (hb i) (hs i) (he i)) ?_
  intro t
  rcases (show t.val = 0 ∨ t.val = 1 by omega) with ht|ht
  · left
    simp only [R,widths,F,two_levels,W,locals,ht,if_true]
    exact .inr (.inl ((class_count_le M hc.finite _ _).trans (Nat.le_succ _)))
  rcases hW with hh|hh
  · left
    simpa [W,locals,F,two_levels,R,widths,ht] using hh
  right
  refine ⟨?_,.inl (by omega)⟩
  simpa [W,locals,activeLayer,F,two_levels,ht] using hh

end Rota.Delta.Layer
