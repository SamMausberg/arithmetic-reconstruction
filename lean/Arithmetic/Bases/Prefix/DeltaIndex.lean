import Arithmetic.Bases.Prefix.DeltaLayout
import Mathlib.Data.Fintype.Sum

/-! Cyclic row coordinates and the unused edge indices of each layer. -/
open Set Function
noncomputable section
namespace Rota.Delta

variable {h m δ : ℕ}

/-- Positions of a column before inserting its two exceptional labels. -/
abbrev Slot (h δ : ℕ) := Early h ⊕ Fin δ

lemma nat_card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_bool]

lemma early_count (h : ℕ) : Nat.card (Early h) = 2*h := by
  rw [Early,Nat.card_prod,Nat.card_fin,nat_card_bool,mul_comm]

lemma slot_count (h δ : ℕ) : Nat.card (Slot h δ) = 2*h + δ := by
  rw [Slot,Nat.card_sum,early_count,Nat.card_fin]

def slotIndex : Slot h δ → ℕ
  | .inl (s,b) => 2*s.val + b.toNat
  | .inr r => 2*h + r.val

lemma slotIndex_lt (p : Slot h δ) : slotIndex p < 2*h+δ := by
  rcases p with ⟨s,b⟩ | r
  · cases b <;> simp only [slotIndex, Bool.toNat_false,Bool.toNat_true] <;> omega
  · exact Nat.add_lt_add_left r.isLt _

lemma slotIndex_inj : Injective (slotIndex (h := h) (δ := δ)) := by
  rintro (⟨s,b⟩ | i) (⟨t,c⟩ | j) he
  · cases b <;> cases c <;>
      simp only [slotIndex,Bool.toNat_false,Bool.toNat_true,Sum.inl.injEq,Prod.mk.injEq] at * <;>
      (have hst : s = t := Fin.ext (by omega); subst t; simp <;> omega)
  · cases b <;> simp only [slotIndex,Bool.toNat_false,Bool.toNat_true] at he <;> omega
  · cases c <;> simp only [slotIndex,Bool.toNat_false,Bool.toNat_true] at he <;> omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel he))

def slotRow (c : ZMod m) (p : Slot h δ) := c + (slotIndex p : ZMod m)

lemma slotRow_bijective [NeZero m] (hm : m = 2*h+δ) (c : ZMod m) :
    Bijective (slotRow (h := h) (δ := δ) c) := by
  have hi : Injective (slotRow (h := h) (δ := δ) c) := by
    intro p q he
    have hh := congrArg ZMod.val (show (slotIndex p : ZMod m) = (slotIndex q : ZMod m) from
      add_left_cancel he)
    have hp : slotIndex p < m := by rw [hm]; exact slotIndex_lt _
    have hq : slotIndex q < m := by rw [hm]; exact slotIndex_lt _
    rw [ZMod.val_natCast_of_lt hp,ZMod.val_natCast_of_lt hq] at hh
    exact slotIndex_inj hh
  exact hi.bijective_of_nat_card_le (by rw [slot_count,Nat.card_zmod,hm])

/-- A pair is indexed by its layer and its initial row. Its two entries use
    that row and the next. The optional singleton layer has one entry per row. -/
abbrev Token (h m δ : ℕ) := (Fin (h+1) × ZMod m × Bool) ⊕ (Fin δ × ZMod m)

def tokenRow : Token h m δ → ZMod m
  | .inl (_,e,b) => e + (b.toNat : ZMod m)
  | .inr (_,r) => r

@[simp] lemma row_left (p : Fin (h+1)) (e : ZMod m) :
    tokenRow (δ := δ) (.inl (p,e,false)) = e := by simp [tokenRow]

@[simp] lemma row_right (p : Fin (h+1)) (e : ZMod m) :
    tokenRow (δ := δ) (.inl (p,e,true)) = e+1 := by simp [tokenRow]

namespace Schedule
variable (S : Schedule h m)

/-- The token corresponding to a position in an early column. -/
def early (i : Early h) : Slot h δ → Token h m δ
  | .inl (s,b) => .inl (S.layer i s,offset (S.centre i) s.val,b)
  | .inr r => .inr (r,offset (S.centre i) h + (r.val : ZMod m))

lemma early_row (i : Early h) (p : Slot h δ) :
    tokenRow (S.early i p) = slotRow (S.centre i) p := by
  rcases p with ⟨s,b⟩ | r <;>
    simp only [early,tokenRow,slotRow,slotIndex,offset,Nat.cast_add,add_assoc]

lemma early_bij [NeZero m] (hm : m = 2*h+δ) (i : Early h) :
    Bijective (fun p : Slot h δ ↦ tokenRow (S.early i p)) := by
  simp only [S.early_row]
  exact slotRow_bijective hm _

lemma early_distinct {i j : Early h} {a b : Slot h δ} (he : S.early i a = S.early j b) :
    i = j ∧ a = b := by
  rcases a with ⟨s,u⟩ | r <;> rcases b with ⟨t,v⟩ | z <;>
    simp only [early, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at he
  · obtain ⟨hi,hst⟩ := S.separate _ _ _ _ he.1 he.2.1
    exact ⟨hi,by rw [hst,he.2.2]⟩
  · obtain ⟨rfl,h⟩ := he
    exact ⟨S.distinct (offset_right (add_right_cancel h)),rfl⟩

/-- At each lower layer, all but the two columns omitting it consume a pair. -/
def active (p : Fin h) : Set (Early h) := {i | i.1 ≠ p}

lemma active_count (p : Fin h) : (active p).ncard + 2 = 2*h := by
  have he : (active p)ᶜ = {(p,false),(p,true)} := by
    ext ⟨i,b⟩
    cases b <;> simp [active]
  have hn := ncard_add_ncard_compl (active p)
  rw [he,ncard_pair (by simp),early_count] at hn
  exact hn

def occupied (p : Fin h) : Set (ZMod m) :=
  {e | ∃ i s, S.layer i s = p.castSucc ∧ offset (S.centre i) s.val = e}

def free (p : Fin h) : Set (ZMod m) := (S.occupied p)ᶜ

lemma occupied_iff (p : Fin h) (i : Early h) :
    (∃ s, S.layer i s = p.castSucc) ↔ i ∈ active p := by
  constructor
  · rintro ⟨s,hs⟩
    change i.1 ≠ p
    intro hh
    apply S.miss i s
    rw [hs,hh]
    rfl
  · intro hi
    apply S.hit
    exact fun he ↦ hi (Fin.ext he.symm)

lemma occupied_count (p : Fin h) : (S.occupied p).ncard = (active p).ncard := by
  have hs : ∀ i : active p, ∃ s, S.layer i.1 s = p.castSucc :=
    fun i ↦ (S.occupied_iff p i.1).mpr i.property
  choose slot hslot using hs
  let e : active p → ZMod m := fun i ↦ offset (S.centre i.1) (slot i).val
  have hi : Injective e := by
    intro i j he
    exact Subtype.ext (S.separate _ _ _ _ ((hslot i).trans (hslot j).symm) he).1
  have he : S.occupied p = range e := by
    ext a
    constructor
    · rintro ⟨i,s,hs',rfl⟩
      let u : active p := ⟨i,(S.occupied_iff p i).mp ⟨s,hs'⟩⟩
      have hsu : slot u = s := S.across i ((hslot u).trans hs'.symm)
      exact ⟨u,by unfold e; rw [hsu]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.1,slot i,hslot i,rfl⟩
  rw [he,ncard_range_of_injective hi,Nat.card_coe_set_eq]

variable [NeZero m]

lemma free_count (hm : m = 2*h+δ) (p : Fin h) : (S.free p).ncard = 2+δ := by
  have hh := ncard_add_ncard_compl (S.occupied p)
  rw [S.occupied_count,Nat.card_zmod] at hh
  have h := active_count p
  unfold free
  omega

lemma spare_centre (hm : m = 2*h+δ) : ∃ z, δ = 1 → z ∉ range S.centre := by
  by_cases hd : δ = 1
  · have hh := ncard_add_ncard_compl (range S.centre)
    rw [ncard_range_of_injective S.distinct,early_count,Nat.card_zmod] at hh
    obtain ⟨z,hz⟩ := (ncard_pos).mp
      (show 0 < (range S.centre)ᶜ.ncard by omega)
    exact ⟨z,fun _ ↦ hz⟩
  · exact ⟨0,fun h ↦ (hd h).elim⟩

end Schedule
end Rota.Delta
