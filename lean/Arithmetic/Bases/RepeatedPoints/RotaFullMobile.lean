import Arithmetic.Bases.RepeatedPoints.RotaFullMoveSpread
import Arithmetic.Bases.RepeatedPoints.RotaFullRect

/-!
# Completion of the active rows of one block

All intermediate operations preserve the fixed cells. The final statement
only records the row sets and the resulting column bases.
-/
noncomputable section
open scoped Classical
namespace Rota.Full.Move

open Set Matroid Girth Girth.Pivot Girth.Route

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β} {T : ι → Set β}
    {n d b : ℕ} {A C : Set ι} {F : Set β} {p : ι × ι → β} {Y : ι → ι → ι × ι}
    {i j k l : ι}

namespace Pad
variable (h : Pad M T A C F p b)
include h

lemma room (hm : Mobile M T n d b A F) (hs : Spread M T d b A F) :
    Rect.Room (M.comap p) Prod.fst p (frozen A C) board (A ×ˢ C) A C n d b := by
  refine ⟨hm.pos,hm.many,hm.few,hm.rows,h.cols,by rw [Set.ncard_prod,h.cols],h.subset,
    by simp [hm.ground],h.top_rank hm hs,?_,?_,fun _ _ ↦ not_not,?_,h.stat,
    fun _ hj ↦ h.dummy hm.ground hj,fun hy hf ↦ live hy hf,
    fun hy hf i _ ↦ h.row_inj hy hf i,
    fun hy hf _ hi _ hj ↦ h.clash hm hy hf hi hj,
    fun hy hf _ hi _ hj ↦ h.hit hm hy hf hi hj,h.supply hm hs⟩
  · intro x y e
    rw [Matroid.comap_closure_eq,Set.mem_preimage,Set.image_singleton,e]
    exact M.mem_closure_of_mem (Set.mem_singleton _) (by simp [hm.ground])
  · intro D hinj hlen
    exact Matroid.comap_indep_iff.mpr
      ⟨hm.high _ (le_trans Set.ncard_image_le hlen),hinj⟩
  exact ⟨⟨fun _ _ e ↦ e,fun x ↦ ⟨x,rfl⟩⟩,fun _ _ ↦ rfl⟩

omit [Fintype β] h in
lemma project (hm : Mobile M T n d b A F) (hY : Layout Prod.fst Y)
    (hy : (M.comap p).IsBase (col Y j)) :
    M.IsBase (Set.range (fun i ↦ p (Y i j))) := by
  have he : p '' col Y j = Set.range (fun i ↦ p (Y i j)) := by
    rw [col,← Set.range_comp]; rfl
  rw [← he]
  obtain ⟨hi,hp⟩ := Matroid.comap_indep_iff.mp hy.indep
  refine hi.isBase_of_eRk_ge (Set.toFinite _) ?_
  rw [hi.eRk_eq_encard,hp.encard_image,← (Set.toFinite (col Y j)).cast_ncard_eq,
    col,Set.ncard_range_of_injective (layout_inj hY j),Nat.card_eq_fintype_card,hm.rows,hm.rank]

lemma descend (hm : Mobile M T n d b A F) (hY : Layout Prod.fst Y)
    (hf : fixes board (frozen A C) Y) (hy : ∀ j, (M.comap p).IsBase (col Y j)) :
    ∃ Z : ι → Fin b → β, Arranged T Z ∧ ∀ j, M.IsBase (Set.range (fun i ↦ Z i j)) := by
  let f : Fin b ≃ C := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,h.cols])
  refine ⟨fun i j ↦ p (Y i (f j).val),fun i ↦ ⟨?_,?_⟩,fun j ↦ project hm hY (hy _)⟩
  · intro j k e
    exact f.injective (Subtype.ext (h.row_inj hY hf i (f j).property (f k).property e))
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact h.row_mem hY hf i (f j).property
  intro hx
  obtain ⟨l,hl,rfl⟩ := (h.row_image hY hf i).symm.subset hx
  obtain ⟨j,he⟩ := f.surjective ⟨l,hl⟩
  exact ⟨j,congrArg (fun u : C ↦ p (Y i u.val)) he⟩

end Pad
end Rota.Full.Move

namespace Rota.Full

theorem mobile (β ι : Type*) [Fintype β] [Fintype ι] : MoveAssertion β ι := by
  intro M T n d b A F X hbn hm hs hx
  obtain ⟨C,p,hp⟩ := Move.pad hbn hm hx
  obtain ⟨Y,hY,hf,hy⟩ := (hp.room hm hs).solve
  exact hp.descend hm hY hf hy

end Rota.Full
