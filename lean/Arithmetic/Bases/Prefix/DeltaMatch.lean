import Arithmetic.Bases.Prefix.DeltaColor

/-! Each terminal column spans the lower levels, and in odd rank carries
    one of the three ordinary labels in the top quotient. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {h m δ : ℕ} {R : Rank α} {F : ℕ → Set α}
  {O : ZMod m → Set α} {z : ZMod m}
  {P : Packets R F h δ O} {S : Schedule h m}

namespace Colouring
variable (C : Colouring P S z)

/-- Inverse to a colour within a row. -/
def cell (j : Fin (2+δ)) (r : ZMod m) : S.Remaining δ :=
  Classical.choose ((C.row r).surjOn (mem_univ j))

lemma cell_row (j : Fin (2+δ)) (r : ZMod m) :
    S.finalRow z (C.cell j r) = r :=
  (Classical.choose_spec ((C.row r).surjOn (mem_univ j))).1

lemma cell_col (j : Fin (2+δ)) (r : ZMod m) :
    C.col (C.cell j r) = j :=
  (Classical.choose_spec ((C.row r).surjOn (mem_univ j))).2

/-- The ordinary entries of a terminal column. -/
def val (j : Fin (2+δ)) (r : ZMod m) := P.finalLabel S z (C.cell j r)

lemma val_range {j : Fin (2+δ)} {u : S.Remaining δ} (hu : C.col u = j) :
    P.finalLabel S z u ∈ range (C.val j) := by
  let r := S.finalRow z u
  have he : C.cell j r = u :=
    (C.row r).injOn (C.cell_row j r) (show S.finalRow z u = r from rfl)
      ((C.cell_col j r).trans hu.symm)
  exact ⟨r,by rw [val,he]⟩

lemma val_inj (r : ZMod m) : Injective (fun j ↦ C.val j r) := by
  intro i j he
  have hh := P.final_inj S z r (C.cell_row i r) (C.cell_row j r) he
  exact (C.cell_col i r).symm.trans ((congrArg C.col hh).trans (C.cell_col j r))

lemma val_mem [NeZero m] (hm : m = 2*h+δ) (hz : δ = 1 → z ∉ range S.centre)
    (j : Fin (2+δ)) (r : ZMod m) :
    C.val j r ∈ O r \ range (fun i ↦ P.earlyLabel S hm i r) :=
  P.final_mem S hm hz (C.cell_row j r)

lemma low_pair [Finite α] (j : Fin (2+δ)) (p : Fin h) :
    ∃ Q ⊆ range (C.val j), Q ⊆ F (p.val+1) ∧ R.over (F p.val) Q = 2 := by
  obtain ⟨u,v,hne,he⟩ := ncard_eq_two.mp (C.counts (some p) j)
  have hu : S.block u = some p ∧ C.col u = j := by
    change u ∈ {w | S.block w = some p ∧ C.col w = j}
    rw [he]
    simp
  have hv : S.block v = some p ∧ C.col v = j := by
    change v ∈ {w | S.block w = some p ∧ C.col w = j}
    rw [he]
    simp
  have hl := P.low_label S z hu.1
  have hr := P.low_label S z hv.1
  refine ⟨_,pair_subset_iff.mpr ⟨C.val_range hu.2,C.val_range hv.2⟩,
    pair_subset_iff.mpr ⟨hl.1,hr.1⟩,?_⟩
  rw [(R.over (F p.val)).pair_cl_iff hl.2 hr.2,
    ← P.cls_low S z hu.1,← P.cls_low S z hv.1]
  intro h
  exact hne (C.proper (some p) (P.cls S z v) ⟨hu.1,h⟩ ⟨hv.1,rfl⟩ (hu.2.trans hv.2.symm))

lemma lower [Finite α] (j : Fin (2+δ)) : F h ⊆ R.cl (range (C.val j)) := by
  apply P.frame.covers_prefix (Nat.le_succ _)
  intro p hp
  exact C.low_pair j ⟨p.val,hp⟩

lemma top_token (hd : δ = 1) {x : α} (hx : x ∈ P.topSet z) :
    ∃ u, S.block u = none ∧ P.finalLabel S z u = x := by
  let a : Fin δ := ⟨0,by omega⟩
  rcases hx with hx | ⟨b,rfl⟩
  · rcases mem_insert_iff.mp hx with hh | hh
    · exact ⟨.inr (a,some false),rfl,hh.symm⟩
    · exact ⟨.inr (a,some true),rfl,(mem_singleton_iff.mp hh).symm⟩
  · exact ⟨.inr (b,none),rfl,rfl⟩

lemma token_top {u : S.Remaining δ} (hu : S.block u = none) :
    P.finalLabel S z u ∈ P.topSet z := by
  obtain ⟨a,b,rfl⟩ := S.none_block hu
  cases b with
  | none => exact Or.inr ⟨a,rfl⟩
  | some b =>
    apply Or.inl
    cases b <;> simp [Packets.onEdge,Packets.finalLabel,Schedule.terminal,topToken,Packets.label]

/-- There is one ordinary top label per colour in odd rank. -/
lemma top_labels (hd : δ = 1) :
    ∃ f : Fin (2+δ) → α, range f = P.topSet z ∧ ∀ j, f j ∈ range (C.val j) := by
  have h (j : Fin (2+δ)) := ncard_eq_one.mp ((C.counts none j).trans hd)
  choose u hu using h
  have hm (j : Fin (2+δ)) : S.block (u j) = none ∧ C.col (u j) = j := by
    change u j ∈ {w | S.block w = none ∧ C.col w = j}
    rw [hu]
    exact mem_singleton _
  refine ⟨fun j ↦ P.finalLabel S z (u j),?_,fun j ↦ C.val_range (hm j).2⟩
  apply Subset.antisymm (range_subset_iff.mpr (fun j ↦ token_top (hm j).1))
  intro x hx
  obtain ⟨v,hv,he⟩ := top_token (S := S) hd hx
  have hv' : v ∈ ({u (C.col v)} : Set (S.Remaining δ)) := by
    rw [← hu]
    exact ⟨hv,rfl⟩
  exact ⟨C.col v,by dsimp; rw [← mem_singleton_iff.mp hv',he]⟩

end Colouring
end Rota.Delta
