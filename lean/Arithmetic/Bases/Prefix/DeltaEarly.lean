import Arithmetic.Bases.Prefix.DeltaSpan

/-! The completed early columns are bases. All labels in a given ordinary
    row are distinct even if different rows use copies of the same element. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {h m δ : ℕ} [NeZero m] {R : Rank α}
  {F : ℕ → Set α} {O : ZMod m → Set α}

namespace Schedule
variable (S : Schedule h m) (hm : m = 2*h+δ)

/-- Inverse to the row index on a column. -/
def atRow (i : Early h) : ZMod m → Slot h δ :=
  (Equiv.ofBijective _ (S.early_bij hm i)).symm

lemma atRow_row (i : Early h) (r : ZMod m) :
    tokenRow (S.early i (S.atRow hm i r)) = r :=
  (Equiv.ofBijective _ (S.early_bij hm i)).apply_symm_apply r

lemma row_atRow (i : Early h) (a : Slot h δ) :
    S.atRow hm i (tokenRow (S.early i a)) = a :=
  (Equiv.ofBijective _ (S.early_bij hm i)).symm_apply_apply a

end Schedule

namespace Packets
variable (P : Packets R F h δ O) (S : Schedule h m) (hm : m = 2*h+δ)

/-- The ordinary entry of row r in an early column i. -/
def earlyLabel (i : Early h) (r : ZMod m) := P.label (S.early i (S.atRow hm i r))

lemma early_mem (i : Early h) (r : ZMod m) : P.earlyLabel S hm i r ∈ O r := by
  have hh := P.label_row (S.early i (S.atRow hm i r))
  rwa [S.atRow_row] at hh

lemma early_inj (r : ZMod m) : Injective (fun i ↦ P.earlyLabel S hm i r) := by
  intro i j he
  have hrow := (S.atRow_row hm i r).trans (S.atRow_row hm j r).symm
  exact (S.early_distinct (P.label_inj hrow he)).1

lemma early_has (i : Early h) (a : Slot h δ) :
    P.label (S.early i a) ∈ range (P.earlyLabel S hm i) :=
  ⟨tokenRow (S.early i a),by rw [earlyLabel,S.row_atRow]⟩

lemma early_edge (i : Early h) (s : Fin h) :
    P.onEdge (S.layer i s) (offset (S.centre i) s.val) ⊆ range (P.earlyLabel S hm i) :=
  pair_subset_iff.mpr
    ⟨P.early_has S hm i (.inl (s,false)),P.early_has S hm i (.inl (s,true))⟩

lemma early_higher (i : Early h) :
    P.higher (S.centre i) i.1.val ⊆ range (P.earlyLabel S hm i) := by
  rintro x (⟨s,hs,hx⟩ | ⟨a,rfl⟩)
  · have hh := P.early_edge S hm i s
    rw [S.above i s hs] at hh
    exact hh hx
  · have hh := P.early_has S hm i (.inr a)
    have ha : a.val = 0 := by have := P.frame.delta; omega
    rw [Schedule.early,ha,Nat.cast_zero,add_zero] at hh
    exact hh

lemma early_lower [Finite α] (i : Early h) :
    F i.1.val ⊆ R.cl (range (P.earlyLabel S hm i)) := by
  apply P.frame.covers_prefix (by omega)
  intro p hp
  obtain ⟨s,hs⟩ := S.hit i p hp.ne
  have he := P.early_edge S hm i s
  rw [hs] at he
  exact ⟨_,he,P.edge_subset _ _,P.edge_rank _ _⟩

/-- Restoring the lower levels to a chosen column makes it spanning. -/
lemma early_spans [Finite α] (i : Early h) (x y : α)
    (hc : R.CompleteAt F P.higher i.1.val (S.centre i) x y) :
    R (range (P.earlyLabel S hm i) ∪ {x,y}) = R univ := by
  unfold Rank.CompleteAt at hc
  rw [union_assoc] at hc
  exact Frame.spans_of_prefix
    ((R.cl_sub_iff _ _).mp ((P.early_lower S hm i).trans (R.cl_mono subset_union_left)))
    (union_subset_union_left _ (P.early_higher S hm i)) hc

end Packets
end Rota.Delta
