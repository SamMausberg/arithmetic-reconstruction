import Arithmetic.Bases.Exchanges.RotaTreeFourAllocation

/-!
# Four-child allocations on a set of columns

Restrict the row and column names to the block C, then lift the
resulting plan. The auxiliary row name is the third column itself.
-/
noncomputable section
namespace Rota.Girth.Rect
open Set Four
open scoped Classical

variable {ι : Type*} {C : Set ι} {b : ℕ} {j : ι}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}

structure LocalFan (C : Set ι) (b : ℕ) (Flag : ι → Option ι → Prop)
    (L : ι → Option ι → Set (ι × ι)) (R : Routes ι) : Prop where
  fan : Four.Fan b Flag L R
  cells : ∀ j o, Flag j o → ∀ i l, (i,l) ∈ L j o → i ∈ C ∧ l ∈ C
  middle : ∀ j i l, R.more j i l ⊆ C
  anchor : ∀ j i l m, R.aux j i l m = m
  final : ∀ j i l m, R.last j i l m ⊆ C

namespace LocalFan

def flags (C : Set ι) (Flag : ι → Option ι → Prop) (j : C) (o : Option C) :=
  Flag j.val (o.map Subtype.val)

def lists (C : Set ι) (L : ι → Option ι → Set (ι × ι)) (j : C) (o : Option C) : Set (C × C) :=
  {u | (u.1.val,u.2.val) ∈ L j.val (o.map Subtype.val)}

def paths (C : Set ι) (R : Routes ι) : Routes C :=
  ⟨fun j i l ↦ Subtype.val ⁻¹' R.more j.val i.val l.val,fun _ _ _ m ↦ m,
    fun j i l m ↦ Subtype.val ⁻¹' R.last j.val i.val l.val m.val⟩

lemma lift (h : LocalFan C b Flag L R)
    {j r t : C} {o : Option C} {E : Set C}
    (hp : Four.Plan (flags C Flag) (lists C L) (paths C R) j o r t E) :
    Four.Plan Flag L R j.val (o.map Subtype.val) r.val t.val (Subtype.val '' E) := by
  induction hp with
  | leaf hf =>
    rw [Set.image_empty]
    exact .leaf hf
  | branch hr he hir hit hm hm' _ _ _ _ hs hab hac had hbc hbd hcd hA hB hC hD =>
    simp only [Set.image_insert_eq,Set.image_union]
    refine .branch hr he (fun e ↦ hir (Subtype.ext e)) (fun e ↦ hit (Subtype.ext e))
      hm hm' hA ?_ hC ?_ ?_ (Set.disjoint_image_of_injective Subtype.val_injective hab)
      (Set.disjoint_image_of_injective Subtype.val_injective hac)
      (Set.disjoint_image_of_injective Subtype.val_injective had)
      (Set.disjoint_image_of_injective Subtype.val_injective hbc)
      (Set.disjoint_image_of_injective Subtype.val_injective hbd)
      (Set.disjoint_image_of_injective Subtype.val_injective hcd)
    · rw [h.anchor]
      exact hB
    · rw [h.anchor]
      exact hD
    simpa only [Set.image_insert_eq,Set.image_singleton,Set.image_union] using
      Set.disjoint_image_of_injective Subtype.val_injective hs

variable [Fintype ι]

private lemma preimage_size {U : Set ι} (hu : U ⊆ C) :
    U.ncard ≤ ((Subtype.val : C → ι) ⁻¹' U).ncard := by
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_image_le (f := Subtype.val))
  exact fun x hx ↦ ⟨⟨x,hu hx⟩,hx,rfl⟩

lemma small_fan (h : LocalFan C b Flag L R) :
    Four.Fan b (flags C Flag) (lists C L) (paths C R) := by
  constructor
  · intro j o ho
    have hs : L j.val (o.map Subtype.val) ⊆
        (fun u : C × C ↦ (u.1.val,u.2.val)) '' lists C L j o := by
      rintro ⟨i,l⟩ hi
      obtain ⟨hiC,hlC⟩ := h.cells _ _ ho i l hi
      exact ⟨(⟨i,hiC⟩,⟨l,hlC⟩),hi,rfl⟩
    exact (h.fan.card _ _ ho).trans ((Set.ncard_le_ncard hs).trans Set.ncard_image_le)
  · intro j o ho i l hi e
    exact h.fan.other _ _ ho i.val l.val hi (congrArg Subtype.val e)
  · intro j o k ho hk hne
    have hd := h.fan.disjoint _ _ _ ho hk
      (fun e ↦ hne (Option.map_injective Subtype.val_injective e))
    exact Set.disjoint_left.mpr fun _ hu hv ↦ Set.disjoint_left.mp hd hu hv
  · intro j o ho i l hi
    exact (h.fan.many _ _ ho i.val l.val hi).trans
      (Nat.mul_le_mul_left 4 (preimage_size (h.middle _ _ _)))
  · intro j o ho i l hi
    exact Function.injective_id.injOn
  · intro j o ho i l hi m hm
    obtain ⟨hj,hl⟩ := h.fan.third _ _ ho i.val l.val hi m.val hm
    exact ⟨fun e ↦ hj (congrArg Subtype.val e),fun e ↦ hl (congrArg Subtype.val e)⟩
  · intro j o ho i l hi m hm
    exact (h.fan.many' _ _ ho i.val l.val hi m.val hm).trans
      (Nat.mul_le_mul_left 4 (preimage_size (h.final _ _ _ _)))
  intro j o ho i l hi m hm a ha
  obtain ⟨hj,hl,hm'⟩ := h.fan.fourth _ _ ho i.val l.val hi m.val hm a.val ha
  exact ⟨fun e ↦ hj (congrArg Subtype.val e),fun e ↦ hl (congrArg Subtype.val e),
    fun e ↦ hm' (congrArg Subtype.val e)⟩

theorem plan (h : LocalFan C b Flag L R) (hC : C.ncard = b)
    (hb : 100000000 ≤ b) (hj : j ∈ C) :
    ∃ E : Set ι, Four.Plan Flag L R j none j j E ∧ 1000*E.ncard ≤ b := by
  have he : Fintype.card C = b := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hC]
  obtain ⟨E,hm,_,hsize⟩ := Four.allocation C b _ _ _ he hb h.small_fan
    ⟨j,hj⟩ none ⟨j,hj⟩ ⟨j,hj⟩
  exact ⟨_,h.lift hm,(Nat.mul_le_mul_left 1000 Set.ncard_image_le).trans hsize⟩

end LocalFan
end Rota.Girth.Rect
