import Arithmetic.Bases.Prefix.DeltaEnd

/-! Assemble the two batches of columns. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι κ β : Type*} {h m δ : ℕ} {F : ℕ → Set α}
  {O : ZMod m → Set α} {X Y : Set α}

abbrev Columns (h δ : ℕ) := Early h ⊕ Fin (2+δ)

lemma columns_card (h δ : ℕ) : Nat.card (Columns h δ) = 2*(h+1)+δ := by
  rw [Columns,Nat.card_sum,early_count,Nat.card_fin]
  omega

lemma join_ranges (f : ι → α) (g : κ → α) :
    range (Sum.elim f g) = range f ∪ range g := by
  ext x
  constructor
  · rintro ⟨i | j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

lemma join_diff {f : ι → α} {g : κ → α}
    (hf : ∀ i, f i ∈ X) (hg : range g = X \ range f) :
    range (Sum.elim f g) = X := by
  rw [join_ranges,hg,union_diff_cancel (range_subset_iff.mpr hf)]

namespace Colouring

variable [NeZero m] [Finite α] {R : Rank α} {P : Packets R F h δ O}
  {S : Schedule h m} {z : ZMod m} (C : Colouring P S z)

/-- Ordinary entries in every column. -/
def table (hm : m = 2*h+δ) : Columns h δ → ZMod m → α :=
  Sum.elim (P.earlyLabel S hm) C.val

lemma table_row (hm : m = 2*h+δ) (hz : δ = 1 → z ∉ range S.centre) (r : ZMod m) :
    range (fun j ↦ C.table hm j r) = O r := by
  let f := fun i ↦ P.earlyLabel S hm i r
  let g := fun j ↦ C.val j r
  have he : (fun j ↦ C.table hm j r) = Sum.elim f g := by
    funext j
    cases j <;> rfl
  have hf : ∀ i, f i ∈ O r := fun i ↦ P.early_mem S hm i r
  have hg : range g ⊆ O r \ range f := range_subset_iff.mpr (fun j ↦ C.val_mem hm hz j r)
  rw [he]
  apply join_diff hf
  apply eq_of_subset_of_ncard_le hg
  have hc := ncard_diff_add_ncard_of_subset (range_subset_iff.mpr hf)
  have hfi : Injective f := P.early_inj S hm r
  have hgi : Injective g := C.val_inj r
  rw [ncard_range_of_injective hfi,early_count,R.base_ncard (P.rows r).1,P.frame.total] at hc
  rw [ncard_range_of_injective hgi,Nat.card_fin]
  omega

end Colouring

namespace Rank

/-- A solution keeping the two exceptional rows separate. -/
def Split (R : Rank α) (O : β → Set α) (X Y : Set α) (ι : Type*) : Prop :=
  ∃ (f : ι → β → α) (x y : ι → α),
    (∀ b, range (fun i ↦ f i b) = O b) ∧ range x = X ∧ range y = Y ∧
      ∀ i, R (range (f i) ∪ {x i,y i}) = R univ

variable [Finite α] {R : Rank α}

/-- Rota for the flag with at least one ordinary row, indexed cyclically. -/
theorem split_cyclic [NeZero m] (hm : m = 2*h+δ)
    (fr : Frame R F h δ) (ho : ∀ i, Adapted R F h (O i)) (hX : R.Base X) (hY : R.Base Y) :
    R.Split O X Y (Columns h δ) := by
  have hn : X.Nonempty := (ncard_pos).mp (by rw [R.base_ncard hX,fr.total]; omega)
  letI : Nonempty α := hn.to_type
  obtain ⟨P⟩ := Packets.exists_packets fr ho
  obtain ⟨c,x,y,hc,_,_,hx,hy,hspan,ht⟩ := choose_centres fr P.candidates
    (show Nat.card (ZMod m) = 2*h+δ by rw [Nat.card_zmod,hm]) hX hY
  obtain ⟨S,rfl⟩ := Schedule.exists_schedule hc
  obtain ⟨z,hz⟩ := S.spare_centre hm
  obtain ⟨C⟩ := Colouring.exists_colouring P S hm hz
  obtain ⟨u,v,hu,hv,he⟩ := C.fill ht
  refine ⟨C.table hm,Sum.elim x u,Sum.elim y v,C.table_row hm hz,
    join_diff hx hu,join_diff hy hv,?_⟩
  rintro (i | j)
  · exact P.early_spans S hm i _ _ (hspan i)
  · exact he j

end Rank
end Rota.Delta
