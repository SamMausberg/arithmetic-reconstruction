import Arithmetic.Bases.Reserves.RiverSpace
import Arithmetic.Bases.Reserves.RiverLocal

/-! # A matroid on the labels, including after projection

Labels in the kernel are retained as loops. This makes each successive
projection a matroid on precisely the same finite type.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule

variable {α V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] {T U : Submodule K V}
    {S R : Set α} {v : α → V}

omit [Fintype α] in
lemma ext_label (h : dimAt v T S < dimAt v T R) :
    ∃ x ∈ R, v x ∉ T ⊔ hull K v S := by
  by_contra! hn
  have hm : T ⊔ hull K v R ≤ T ⊔ hull K v S := sup_le le_sup_left (hull_le hn)
  unfold dimAt at h
  exact h.not_ge (Submodule.finrank_mono hm)

def proj (v : α → V) (T : Submodule K V) : Matroid α :=
  (IndepMatroid.ofFinite (Set.toFinite univ)
    (fun S ↦ dimAt v T S = finrank K T + S.ncard)
    (by change dimAt v T ∅ = _; rw [dimAt,hull_empty,sup_bot_eq,ncard_empty,Nat.add_zero])
    (by
      intro S R hr h
      have h₁ := dimAt_join v T S (R \ S)
      rw [union_diff_cancel h] at h₁
      have h₂ := ncard_diff_add_ncard_of_subset h
      have h₃ := dimAt_cap v T S
      omega)
    (by
      intro S R hs hr h
      obtain ⟨x,hx,hx'⟩ := ext_label (show dimAt v T S < dimAt v T R by omega)
      have he : x ∉ S := fun h' ↦ hx' ((show hull K v S ≤ T ⊔ hull K v S from le_sup_right) (hull_mem h'))
      exact ⟨x,hx,he,by change dimAt v T (insert x S) = _; rw [dimAt_insert hx',ncard_insert_of_notMem he]; omega⟩)
    (fun _ _ ↦ Set.subset_univ _)).matroid

@[simp] lemma proj_ground (v : α → V) (T : Submodule K V) :
    (proj v T).E = univ := rfl

lemma proj_indep (v : α → V) (T : Submodule K V) (S : Set α) :
    (proj v T).Indep S ↔ dimAt v T S = finrank K T + S.ncard := Iff.rfl

lemma proj_rank (v : α → V) (T : Submodule K V) (S : Set α) :
    finrank K T + rk (proj v T) S = dimAt v T S := by
  obtain ⟨R,hR⟩ := (proj v T).exists_isBasis S (by simp)
  have he := (proj_indep v T R).mp hR.indep
  have hc : rk (proj v T) S = R.ncard := by
    rw [rk,← hR.encard_eq_eRk,← Set.ncard_def]
  rw [hc,← he]
  refine le_antisymm (dimAt_mono hR.subset) (le_of_not_gt ?_)
  intro h
  obtain ⟨x,hx,ho⟩ := ext_label h
  have hn : x ∉ R := fun m ↦ ho ((show hull K v R ≤ T ⊔ hull K v R from le_sup_right) (hull_mem m))
  have hi : (proj v T).Indep (insert x R) := by
    rw [proj_indep,dimAt_insert ho,ncard_insert_of_notMem hn]
    omega
  have hs : x ∈ (proj v T).closure S :=
    (proj v T).mem_closure_of_mem hx (by simp)
  rw [← hR.closure_eq_closure] at hs
  exact ((hR.indep.insert_indep_iff_of_notMem hn).mp hi).2 hs

lemma proj_closure (v : α → V) (T : Submodule K V) (S : Set α) (x : α) :
    x ∈ (proj v T).closure S ↔ v x ∈ T ⊔ hull K v S := by
  have h₁ := proj_rank v T S
  have h₂ := proj_rank v T (insert x S)
  constructor
  · intro hx
    rw [Pivot.rank_mem hx] at h₂
    by_contra ho
    rw [dimAt_insert ho] at h₂
    omega
  intro hv
  by_contra hn
  rw [Pivot.rank_out (by simp) hn,dimAt_eq hv] at h₂
  omega

lemma proj_extend (h : U ≤ T) (hi : (proj v T).Indep S) :
    (proj v U).Indep S := by
  rw [proj_indep] at hi ⊢
  have := gain v S h
  have := dimAt_cap v U S
  omega

lemma proj_span (hb : (proj v T).IsBase S) (hs : hull K v univ = ⊤) :
    T ⊔ hull K v S = ⊤ := by
  apply top_unique
  rw [← hs]
  apply hull_le
  intro x _
  apply (proj_closure _ _ _ _).mp
  rw [hb.closure_eq]
  exact mem_univ _

lemma proj_base_card (hb : (proj v T).IsBase S) (hs : hull K v univ = ⊤) :
    finrank K T + S.ncard = finrank K V := by
  rw [← (proj_indep v T S).mp hb.indep,dimAt,proj_span hb hs,finrank_top]

lemma proj_spanning_base (h : T ⊔ hull K v S = ⊤)
    (hi : (proj v T).Indep S) : (proj v T).IsBase S := by
  apply hi.isBase_of_eRk_ge (Set.toFinite _)
  rw [Matroid.eRank_def,proj_ground,← Pivot.eRk_cast,← Pivot.eRk_cast,ENat.coe_le_coe]
  have hm := proj_rank v T univ
  have hS := proj_rank v T S
  rw [dimAt,h,finrank_top] at hS
  have hle : dimAt v T univ ≤ finrank K V := by
    rw [← finrank_top K V]
    unfold dimAt
    exact Submodule.finrank_mono (show T ⊔ hull K v univ ≤ (⊤ : Submodule K V) from le_top)
  omega

end Rota.Girth.River
