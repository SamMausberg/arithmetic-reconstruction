import Arithmetic.Bases.Exceptional.RotaTwoRowsColor

/-!
# The free binary systems of two colored rows

A pair of marked copies crossing each partition gives balance. A common
feasible word places a permutation of each row and completes every slot.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] [DecidableEq ι]
variable {Q : ι → Rank α} {B C : Finset α} {c : ι → α → Bool}
variable {s t : ι → α} {w : Word ι} {i : ι} {x : α} {b : Bool}

/-- A row ordered by its destination slots. -/
structure Orders (B : Finset α) (s : ι → α) : Prop where
  inj : Function.Injective s
  mem : ∀ i, s i ∈ B

/-- The required conclusion for a system of slot projections. -/
def Completes (Q : ι → Rank α) (B C : Finset α) : Prop :=
  ∃ s t : ι → α, Orders B s ∧ Orders C t ∧ ∀ i, 2 ≤ Q i {s i,t i}

/-- The order realizes a particular binary word. -/
structure Places (B : Finset α) (c : ι → α → Bool) (w : Word ι) (s : ι → α) : Prop
    extends Orders B s where
  color : ∀ i, c i (s i) = w i

/-- The items of one row offering the specified color at a slot. -/
def sides (B : Finset α) (c : ι → α → Bool) (p : Side ι) : Finset α :=
  B.filter (fun x ↦ c p.1 x = p.2)

/-- Free rank on a row, expanded to its two sides per slot. -/
def sys (B : Finset α) (c : ι → α → Bool) : Rank (Side ι) := (Rank.free α).expand (sides B c)

omit [DecidableEq α] [DecidableEq ι] in
@[simp] theorem mem_sides : x ∈ sides B c (i,b) ↔ x ∈ B ∧ c i x = b := mem_filter

theorem sys_apply (B : Finset α) (c : ι → α → Bool) (A : Finset (Side ι)) :
    sys B c A = (A.biUnion (sides B c)).card := rfl

omit [DecidableEq ι] in
theorem sides_subset (B : Finset α) (c : ι → α → Bool) (A : Finset (Side ι)) :
    A.biUnion (sides B c) ⊆ B := by
  intro x hx
  obtain ⟨⟨i,b⟩, _, hx⟩ := mem_biUnion.mp hx
  exact (mem_sides.mp hx).1

variable [Fintype ι]

omit [DecidableEq ι] in
theorem Orders.image (hs : Orders B s) (hB : B.card = Fintype.card ι) : univ.image s = B := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun i _ ↦ hs.mem i)
  rw [card_image_of_injective _ hs.inj, hB, card_univ]

omit [DecidableEq ι] in
theorem Orders.onto (hs : Orders B s) (hB : B.card = Fintype.card ι) (hx : x ∈ B) :
    ∃ k, s k = x := by
  obtain ⟨k, _, he⟩ := mem_image.mp (hs.image hB ▸ hx : x ∈ univ.image s)
  exact ⟨k, he⟩

theorem valid (hB : B.card = Fintype.card ι) (c : ι → α → Bool) : Valid (sys B c) univ := by
  refine ⟨fun A ↦ ?_, fun i _ ↦ ?_⟩
  · rw [sys_apply, card_univ, ← hB]
    exact card_le_card (sides_subset _ _ _)
  have he : (pair i).biUnion (sides B c) = B := by
    apply Subset.antisymm (sides_subset _ _ _)
    exact fun x hx ↦ mem_biUnion.mpr ⟨(i,c i x), mem_pair.mpr rfl, mem_sides.mpr ⟨hx,rfl⟩⟩
  rw [sys_apply, he, hB, card_univ]

theorem Marks.balanced {f : Side α → ι} {a d : ι → Side α}
    (hm : Marks Q B f a d) (hc : ∀ i, c i (a i).1 ≠ c i (d i).1) :
    Balanced (sys B c) univ := by
  have hex : ∀ p : Side ι, ∃ z : Side α, f z = p.1 ∧ z.1 ∈ sides B c p := by
    rintro ⟨i,b⟩
    by_cases he : c i (a i).1 = b
    · exact ⟨a i, (hm.left i).2, mem_sides.mpr ⟨(hm.left i).1, he⟩⟩
    have he' : c i (d i).1 = b := by
      rw [Bool.eq_not_of_ne (Ne.symm (hc i)), Bool.eq_not_of_ne he, Bool.not_not]
    exact ⟨d i, (hm.right i).2, mem_sides.mpr ⟨(hm.right i).1, he'⟩⟩
  choose z hz hs using hex
  have hinj : Function.Injective z := by
    rintro ⟨i,b⟩ ⟨k,e⟩ h
    have hj : i = k := (hz (i,b)).symm.trans ((congrArg f h).trans (hz (k,e)))
    subst k
    have he := (mem_sides.mp (hs (i,b))).2
    rw [h, (mem_sides.mp (hs (i,e))).2] at he
    exact Prod.ext rfl he.symm
  intro A _
  have hsub : A.image z ⊆ offered (A.biUnion (sides B c)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mem_offered.mpr (mem_biUnion.mpr ⟨q, hq, hs q⟩)
  have hh := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_offered] at hh
  exact hh

theorem place [Nonempty α] (hw : Feas (sys B c) univ w) : ∃ s, Places B c w s := by
  unfold sys at hw
  obtain ⟨s, hs, hi, _⟩ := hw.distinct (fun _ ↦ le_rfl)
  exact ⟨s, ⟨⟨fun i k h ↦ hi (mem_univ i) (mem_univ k) h,
    fun i ↦ (mem_sides.mp (hs i (mem_univ i))).1⟩,
    fun i ↦ (mem_sides.mp (hs i (mem_univ i))).2⟩⟩

omit [DecidableEq ι] [Fintype ι] in
theorem complete_slot {v : Word ι} (h : Separates (Q i) (B ∪ C) (c i))
    (hs : Places B c w s) (ht : Places C (reverse c) v t) (he : w i = v i) :
    2 ≤ Q i {s i,t i} := by
  apply h _ (mem_union.mpr (.inl (hs.mem i))) _ (mem_union.mpr (.inr (ht.mem i)))
  rw [hs.color, he, ← ht.color]
  simp

theorem completes_of_common [Nonempty α] (hc : ∀ i, Separates (Q i) (B ∪ C) (c i))
    (hw : Common (sys B c) (sys C (reverse c)) univ) : Completes Q B C := by
  obtain ⟨w, h, h'⟩ := hw
  obtain ⟨s, hs⟩ := place h
  obtain ⟨t, ht⟩ := place h'
  exact ⟨s, t, hs.toOrders, ht.toOrders, fun i ↦ complete_slot (hc i) hs ht rfl⟩

end Rota.TwoRows
