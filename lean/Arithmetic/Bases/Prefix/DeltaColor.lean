import Arithmetic.Bases.Prefix.DeltaEarly
import Arithmetic.Bases.Arrays.RotaEquitable

/-! Colour the remaining ordinary labels in their rows and blocks. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {h m δ : ℕ} {R : Rank α} {F : ℕ → Set α}
  {O : ZMod m → Set α} {z : ZMod m}

namespace Schedule
variable (S : Schedule h m)

/-- Row of a terminal token. -/
def finalRow (z : ZMod m) (u : S.Remaining δ) := tokenRow (S.terminal z u)

/-- On the lower blocks this index controls how often a direction occurs. -/
def edgeIndex : S.Remaining δ → ZMod m
  | .inl ⟨_,e,_⟩ => e.val
  | .inr _ => 0

lemma some_block {p : Fin h} {u : S.Remaining δ} (hu : S.block u = some p) :
    ∃ (e : S.free p) (b : Bool), u = .inl ⟨p,e,b⟩ := by
  rcases u with ⟨q,e,b⟩ | x
  · obtain rfl := Option.some.inj hu
    exact ⟨e,b,rfl⟩
  · contradiction

lemma none_block {u : S.Remaining δ} (hu : S.block u = none) :
    ∃ (a : Fin δ) (b : Option Bool), u = .inr (a,b) := by
  rcases u with x | ⟨a,b⟩
  · rcases x with ⟨q,e,b⟩
    contradiction
  · exact ⟨a,b,rfl⟩

end Schedule

namespace Packets
variable (P : Packets R F h δ O) (S : Schedule h m)

/-- The label of a terminal token. -/
def finalLabel (z : ZMod m) (u : S.Remaining δ) := P.label (S.terminal z u)

/-- The direction inside the block. The top block has a single class,
    as only one of its members is used in each column. -/
def cls (z : ZMod m) (u : S.Remaining δ) : Set α :=
  match S.block u with
  | none => ∅
  | some p => (R.over (F p.val)).cl {P.finalLabel S z u}

lemma cls_low (z : ZMod m) {u : S.Remaining δ} {p : Fin h} (hu : S.block u = some p) :
    P.cls S z u = (R.over (F p.val)).cl {P.finalLabel S z u} := by
  rw [cls,hu]

lemma low_label (z : ZMod m) {u : S.Remaining δ} {p : Fin h} (hu : S.block u = some p) :
    P.finalLabel S z u ∈ F (p.val+1) ∩ (R.over (F p.val)).live := by
  obtain ⟨e,b,rfl⟩ := S.some_block hu
  have hl := (R.over (F p.val)).pair_live (P.edgePair p.castSucc e.val)
  exact ⟨(P.label_between p.castSucc e.val b).1,by cases b; exact hl.1; exact hl.2⟩

lemma final_inj (z : ZMod m) (r : ZMod m) :
    InjOn (P.finalLabel S z) {u | S.finalRow z u = r} := by
  intro u hu v hv he
  have hh : S.finalRow z u = S.finalRow z v := (show S.finalRow z u = r from hu).trans
    (show S.finalRow z v = r from hv).symm
  exact S.terminal_inj P.frame.delta z (P.label_inj hh he)

variable [NeZero m]

lemma final_mem (hm : m = 2*h+δ) (hz : δ = 1 → z ∉ range S.centre)
    {u : S.Remaining δ} {r : ZMod m} (hu : S.finalRow z u = r) :
    P.finalLabel S z u ∈ O r \ range (fun i ↦ P.earlyLabel S hm i r) := by
  refine ⟨hu ▸ P.label_row (S.terminal z u),?_⟩
  rintro ⟨i,he⟩
  exact S.terminal_disjoint P.frame.delta hz i (S.atRow hm i r) u
    (P.label_inj ((S.atRow_row hm i r).trans hu.symm) he)

variable [Finite α]

include P in
lemma row_count (hm : m = 2*h+δ) (hz : δ = 1 → z ∉ range S.centre) :
    ∀ r, {u : S.Remaining δ | S.finalRow z u = r}.ncard = 2+δ := by
  apply uniform_fibres
  · rw [S.terminal_count hm P.frame.delta,Nat.card_zmod]
  intro r
  have hc := ncard_diff_add_ncard_of_subset
    (range_subset_iff.mpr (show ∀ i, P.earlyLabel S hm i r ∈ O r from fun i ↦ P.early_mem S hm i r))
  rw [ncard_range_of_injective (P.early_inj S hm r),early_count,
    R.base_ncard (P.rows r).1,P.frame.total] at hc
  apply le_trans (ncard_le_ncard_of_injOn (P.finalLabel S z)
    (fun _ hu ↦ P.final_mem S hm hz hu) (P.final_inj S z r))
  omega

omit [NeZero m] in
/-- The two sides of each remaining edge have different directions. -/
lemma cls_edge (z : ZMod m) (p : Fin h) (e : S.free p) :
    P.cls S z (.inl ⟨p,e,false⟩) ≠ P.cls S z (.inl ⟨p,e,true⟩) := by
  have hp := P.edgePair p.castSucc e.val
  have hl := (R.over (F p.val)).pair_live hp
  exact ((R.over (F p.val)).pair_cl_iff hl.1 hl.2).mp hp

lemma cls_count (hm : m = 2*h+δ) (z : ZMod m) (g : Option (Fin h)) (k : Set α) :
    {u | S.block u = g ∧ P.cls S z u = k}.ncard ≤ 2+δ := by
  cases g with
  | none =>
    have hh := S.block_count hm P.frame.delta none
    apply le_trans (ncard_le_ncard (show {u | S.block u = none ∧ P.cls S z u = k} ⊆
      {u : S.Remaining δ | S.block u = none} from fun _ hu ↦ hu.1))
    rw [hh,Schedule.mult]
    simpa using Nat.mul_le_mul_left (2+δ) P.frame.delta
  | some p =>
    rw [← S.free_count hm p]
    apply ncard_le_ncard_of_injOn S.edgeIndex
    · rintro u ⟨hu,_⟩
      obtain ⟨e,b,rfl⟩ := S.some_block hu
      exact e.property
    · rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ he
      obtain ⟨e,b,rfl⟩ := S.some_block hu
      obtain ⟨d,c,rfl⟩ := S.some_block hv
      obtain rfl : e = d := Subtype.ext he
      cases b <;> cases c
      · rfl
      · exact (P.cls_edge S z p e (hu'.trans hv'.symm)).elim
      · exact (P.cls_edge S z p e (hv'.trans hu'.symm)).elim
      · rfl

end Packets

/-- A balanced proper colouring of terminal tokens. -/
structure Colouring (P : Packets R F h δ O) (S : Schedule h m) (z : ZMod m) where
  col : S.Remaining δ → Fin (2+δ)
  row : ∀ r, BijOn col {u | S.finalRow z u = r} univ
  counts : ∀ g j, {u | S.block u = g ∧ col u = j}.ncard = Schedule.mult δ g
  proper : ∀ g k, InjOn col {u | S.block u = g ∧ P.cls S z u = k}

theorem Colouring.exists_colouring [Finite α] [NeZero m]
    (P : Packets R F h δ O) (S : Schedule h m)
    (hm : m = 2*h+δ) (hz : δ = 1 → z ∉ range S.centre) : Nonempty (Colouring P S z) := by
  obtain ⟨col,hr,hc,hp⟩ := Rota.equitable (S.finalRow z) S.block (P.cls S z) (2+δ)
    (Schedule.mult δ) (P.row_count S hm hz) (S.block_count hm P.frame.delta) (P.cls_count S hm z)
  exact ⟨⟨col,hr,hc,hp⟩⟩

end Rota.Delta
