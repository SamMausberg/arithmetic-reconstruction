import Arithmetic.Bases.Prefix.DeltaOmitTurn

/-! One or two alternating paths remove exactly one designated point on each side. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave
namespace Rota.Delta.Omit

variable {α ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {I P Q J : Set (Fin n)} {D D' : Set ι} {j l k : Fin n} {i : ι}
    {S T F G : Set α} {x y : α}

def Exit (A : ι → Fin n → α) (j l : Fin n) (D : Set ι) (S : Set α) : Prop :=
  Disjoint (front A j l D) (column A l) ∧ (S ∩ front A j l D).ncard = 1

lemma exit_one (h : front A j l D = {x}) (hx : x ∈ S) (ho : x ∉ column A l) :
    Exit A j l D S := by
  rw [Exit,h,disjoint_singleton_left,inter_eq_right.mpr (singleton_subset_iff.mpr hx),ncard_singleton]
  exact ⟨ho,rfl⟩

lemma exit_two (h : front A j l D = {x}) (hx : x ∈ S) (ho : x ∉ column A l)
    (h' : front A j l D' = {y}) (hy : y ∉ S) (ho' : y ∉ column A l) :
    Exit A j l (D ∪ D') S := by
  have hh : front A j l (D ∪ D') ⊆ ({x} : Set α) ∪ {y} := by
    rw [← h,← h']
    exact front_union
  refine ⟨Disjoint.mono_left hh (disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr ho,disjoint_singleton_left.mpr ho'⟩),?_⟩
  refine ncard_eq_one.mpr ⟨x,Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz,hf⟩
    exact (hh hf).resolve_right fun he ↦ hy ((show z = y from he) ▸ hz)
  exact singleton_subset_iff.mpr ⟨hx,front_keep (by rw [h]; exact mem_singleton _) ho subset_union_left⟩

variable [Fintype ι]

lemma paths (hA : ∀ k, Injective (fun i ↦ A i k)) (hs : S ⊆ column A j) (ht : T ⊆ column A l)
    (hs' : ¬ S ⊆ column A l) (ht' : ¬ T ⊆ column A j) :
    ∃ D : Set ι, Exit A j l D S ∧ Exit A l j D T := by
  obtain ⟨x,hx,ho⟩ := not_subset.mp hs'
  obtain ⟨D,hxD,y,ho',hyD⟩ := one_path hA (show x ∈ column A j \ column A l from ⟨hs hx,ho⟩)
  by_cases hy : y ∈ T
  · exact ⟨D,exit_one hxD hx ho,exit_one hyD hy ho'⟩
  obtain ⟨y',hy',he⟩ := not_subset.mp ht'
  obtain ⟨D',hyD',x',he',hxD'⟩ := one_path hA (show y' ∈ column A l \ column A j from ⟨ht hy',he⟩)
  by_cases hx' : x' ∈ S
  · exact ⟨D',exit_one hxD' hx' he',exit_one hyD' hy' he⟩
  exact ⟨D ∪ D',exit_two hxD hx ho hxD' hx' he',by
    rw [union_comm]
    exact exit_two hyD' hy' he hyD hy ho'⟩

/-- The two new columns lose exactly one member of each selected core.
Their intersection cannot acquire any new point. -/
lemma pair (hA : Proper B A) (hs : S ⊆ column A j) (ht : T ⊆ column A l)
    (hs' : ¬ S ⊆ column A l) (ht' : ¬ T ⊆ column A j) :
    ∃ A' : ι → Fin n → α, Proper B A' ∧
      (S \ column A' j).ncard = 1 ∧ (T \ column A' l).ncard = 1 ∧
      column A' j ∩ column A' l ⊆ column A j ∩ column A l ∧
      ∀ k, k ≠ j → k ≠ l → column A' k = column A k := by
  obtain ⟨D,hj,hl⟩ := paths hA.col hs ht hs' ht'
  exact ⟨_,change_proper hA hj.1 hl.1,by rw [removed hA.col hs]; exact hj.2,
    by rw [change_symm,removed hA.col ht]; exact hl.2,intersection hA.col j l D,
    fun _ hk hk' ↦ change_out A D hk hk'⟩

end Rota.Delta.Omit
