import Arithmetic.Bases.Packing.MatroidPathWalk

/-! Charging repeated colours without materializing a rooted tree.
A path can have at most one uncharged departure for any colour. A new
endpoint of that colour pays for this last departure, if there was one. -/

namespace Rota.Path
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def row (c : α → ι) (R : Finset α) (i : ι) : Finset α := R.filter fun z ↦ c z = i
def col (b : α → ι) (f : α) (R : Finset α) (j : ι) : Finset α :=
  R.filter fun z ↦ z ≠ f ∧ b z = j

/-- P records blocked destinations by colour. U records colours used
by destination, counting each distinct colour at most once. -/
structure Ledger (c b : α → ι) (f : α) (R : Finset α) (P U : ι → Finset ι) : Prop where
  rows : ∀ i, (P i).card ≤ (row c R i).card - 1
  cols : ∀ j, (U j).card ≤ (col b f R j).card
  paid : ∀ i j, j ∈ P i → i ∈ U j

/-- Budget of the used destinations e on a single path to x. -/
structure Budget (c : α → ι) (R : Finset α) (P U : ι → Finset ι)
    (x : α) (e : ι → Finset ι) : Prop where
  ended : e (c x) ⊆ P (c x)
  column : ∀ i j, j ∈ e i → i ∈ U j
  unit : ∀ i, (e i \ P i).card ≤ 1
  start : ∀ i, row c R i = ∅ → e i = ∅

def pay (c : α → ι) (S : Finset α) (P e : ι → Finset ι) (i : ι) : Finset ι :=
  if (row c S i).Nonempty then P i ∪ e i else P i

variable {c b : α → ι} {f : α} {R S : Finset α} {P U : ι → Finset ι}
  {x y : α} {e : ι → Finset ι} {j : ι}

omit [DecidableEq α] in
lemma sub_pay (c : α → ι) (S : Finset α) (P e : ι → Finset ι) (i : ι) :
    P i ⊆ pay c S P e i := by
  unfold pay
  split
  · exact subset_union_left
  · exact Subset.rfl

omit [DecidableEq α] in
lemma Budget.pay_cost (L : ∀ i, (P i).card ≤ (row c R i).card - 1)
    (v : Budget c R P U x e) (i : ι) : (P i ∪ e i).card ≤ (row c R i).card := by
  by_cases h : row c R i = ∅
  · rw [v.start _ h, union_empty]
    exact (L i).trans (Nat.sub_le _ _)
  have hpos : 0 < (row c R i).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have hu := card_union_le (P i) (e i \ P i)
  rw [union_sdiff_self_eq_union] at hu
  have hr := L i
  have hunit := v.unit i
  omega

lemma Ledger.advance (L : Ledger c b f R P U) (v : Budget c R P U x e)
    (hdis : Disjoint R S) (hS : S.Nonempty)
    (hcol : ∀ z ∈ S, z ≠ f ∧ b z = j) :
    Ledger c b f (R ∪ S) (pay c S P e) (extend U j (c x)) where
  rows i := by
    have hf : row c (R ∪ S) i = row c R i ∪ row c S i := filter_union _ _ _
    have hd : Disjoint (row c R i) (row c S i) :=
      hdis.mono (filter_subset _ _) (filter_subset _ _)
    rw [hf, card_union_of_disjoint hd]
    unfold pay
    split
    · rename_i h
      have hpos := card_pos.mpr h
      have hc := v.pay_cost L.rows i
      omega
    · have h := L.rows i
      omega
  cols k := by
    have hf : col b f (R ∪ S) k = col b f R k ∪ col b f S k := filter_union _ _ _
    have hd : Disjoint (col b f R k) (col b f S k) :=
      hdis.mono (filter_subset _ _) (filter_subset _ _)
    rw [hf, card_union_of_disjoint hd]
    unfold extend
    split
    · rename_i h
      subst k
      have hp : 0 < (col b f S j).card := by
        obtain ⟨z, hz⟩ := hS
        exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hcol z hz⟩⟩
      have hi := card_insert_le (c x) (U j)
      have h := L.cols j
      omega
    · exact (L.cols k).trans (Nat.le_add_right _ _)
  paid i k hk := by
    apply subset_extend _ _ _ _
    unfold pay at hk
    split at hk
    · rcases mem_union.mp hk with hk | hk
      · exact L.paid i k hk
      · exact v.column i k hk
    · exact L.paid i k hk

lemma Budget.lift {z : α} {a : ι → Finset ι}
    (v : Budget c R P U z a) (S : Finset α) (e : ι → Finset ι) (i j : ι) :
    Budget c (R ∪ S) (pay c S P e) (extend U j i) z a where
  ended := v.ended.trans (sub_pay _ _ _ _ _)
  column k l hl := subset_extend _ _ _ _ (v.column k l hl)
  unit k := by
    refine le_trans (card_le_card ?_) (v.unit k)
    intro l hl
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hl
    exact mem_sdiff.mpr ⟨h₁, fun h ↦ h₂ (sub_pay _ _ _ _ _ h)⟩
  start k hk := by
    apply v.start
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_filter.mp hz
    have h : z ∈ row c (R ∪ S) k := mem_filter.mpr ⟨mem_union_left _ hz₁, hz₂⟩
    simp [hk] at h

lemma Budget.append (v : Budget c R P U x e) (hx : x ∈ R)
    (hy : y ∈ S) (hneq : c y ≠ c x) (j : ι) :
    Budget c (R ∪ S) (pay c S P e) (extend U j (c x)) y (extend e (c x) j) where
  ended := by
    have h : (row c S (c y)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
    rw [pay, if_pos h, extend, if_neg hneq]
    exact subset_union_right
  column k l hl := by
    unfold extend at hl
    split at hl
    · rename_i h
      subst k
      rcases mem_insert.mp hl with heq | hl
      · subst l
        simp [extend]
      · exact subset_extend _ _ _ _ (v.column _ _ hl)
    · exact subset_extend _ _ _ _ (v.column _ _ hl)
  unit k := by
    unfold extend
    split
    · rename_i h
      subst k
      have hsub : insert j (e (c x)) \ pay c S P e (c x) ⊆ {j} := by
        intro z hz
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
        rcases mem_insert.mp h₁ with rfl | h₁
        · exact mem_singleton_self _
        · exact (h₂ (sub_pay _ _ _ _ _ (v.ended h₁))).elim
      simpa using card_le_card hsub
    · exact (v.lift S e (c x) j).unit k
  start k hk := by
    have hne : k ≠ c x := by
      rintro rfl
      have h : x ∈ row c (R ∪ S) (c x) := mem_filter.mpr ⟨mem_union_left _ hx, rfl⟩
      simp [hk] at h
    rw [extend, if_neg hne]
    exact (v.lift S e (c x) j).start k hk

end Rota.Path
