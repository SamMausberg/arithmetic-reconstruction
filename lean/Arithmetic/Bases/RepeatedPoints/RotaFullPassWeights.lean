import Arithmetic.Bases.RepeatedPoints.RotaFullPassCore
import Arithmetic.Bases.RepeatedPoints.RotaFullFlow

/-! Repair the margins on each row without losing any usable cell.
The resulting integer capacities leave a large flexible part of each block. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pass
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X} {Z : Action β ι L h}


def need (X : Config M B n d L h k m) (i : ι) (s : Block L h) : ℕ :=
  if s ∈ X.passive i then X.size s else 0

def target (X : Config M B n d L h k m) (g : Draw β ι L h) (i : ι) (s : Block L h) : ℝ :=
  (need X i s:ℝ) - (claim g i s).ncard

def cap (X : Config M B n d L h k m) (g : Draw β ι L h) (i : ι) (s : Block L h) : ℕ :=
  need X i s - (claim g i s).ncard

def provisional (D : Delivery X Y Z) (g : Draw β ι L h) (i : ι) (p : β) (s : Block L h) : ℝ :=
  if p ∈ free B Z g i then D.f i p s else 0

def cell (X : Config M B n d L h k m) (Y : Template X) (Z : Action β ι L h)
    (g : Draw β ι L h) (i : ι) (p : β) (s : Block L h) : Prop :=
  p ∈ free B Z g i ∧ s ∈ X.passive i ∧ flexible X Y.S p s

lemma total_need (H : Special X Y Z) (i : ι) :
    ∑ s, need X i s = (remainder B Z i).ncard := by
  have he : (remainder B Z i).ncard + ∑ s, (placed B Z i s).ncard = n :=
    (option_count (B i) (Z i)).trans (X.input.sizes i)
  have hs (s : Block L h) : need X i s + (placed B Z i s).ncard = X.size s := by
    unfold need
    by_cases h : s ∈ X.passive i
    · have he : placed B Z i s = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp ↦ (H.allowed i p s hp.2).2.1 h
      simp [h,he]
    simp [h,H.count i s h]
  apply Nat.add_right_cancel (m:=∑ s, (placed B Z i s).ncard)
  rw [← Finset.sum_add_distrib,he]
  simpa only [hs] using (Finset.sum_congr rfl (fun s _ ↦ hs s)).trans X.groups.total

variable {D : Delivery X Y Z} {g : Draw β ι L h} {i : ι} {p : β} {s : Block L h}

lemma zero_provisional (D : Delivery X Y Z) (hc : ¬ cell X Y Z g i p s) :
    provisional D g i p s = 0 := by
  unfold provisional
  split
  · rename_i hp
    exact D.none i p s (fun h ↦ hc ⟨hp,h.2⟩)
  rfl

lemma range_provisional (D : Delivery X Y Z) (hc : cell X Y Z g i p s) :
    1/(10*(k:ℝ)) ≤ provisional D g i p s ∧ provisional D g i p s ≤ 100*L/k := by
  rw [provisional,if_pos hc.1]
  exact D.range i p hc.1.1 s hc.2.1 hc.2.2

lemma pos_provisional (D : Delivery X Y Z) (hc : cell X Y Z g i p s) :
    0 < provisional D g i p s := by
  have := X.par.rkp
  exact lt_of_lt_of_le (by positivity) (range_provisional D hc).1

structure Corrected (X : Config M B n d L h k m) (Y : Template X)
    (Z : Action β ι L h) (g : Draw β ι L h) (i : ι) (w : β → Block L h → ℝ) : Prop where
  row : ∀ p, ∑ s, w p s = bit (p ∈ free B Z g i)
  col : ∀ s, ∑ p, w p s = target X g i s
  zero : ∀ p s, ¬ cell X Y Z g i p s → w p s = 0
  range : ∀ p s, cell X Y Z g i p s → 1/(20*(k:ℝ)) ≤ w p s ∧ w p s ≤ 200*L/k

namespace First
variable (F : First D g)
include F

lemma row (i : ι) (p : β) :
    ∑ s, provisional D g i p s = bit (p ∈ free B Z g i) := by
  by_cases hp : p ∈ free B Z g i
  · simp only [provisional,if_pos hp,bit_of_true hp]
    exact D.total i p hp.1 (F.missed hp)
  simp [provisional,hp]

lemma margins (H : Special X Y Z) (i : ι) :
    ∑ s, target X g i s = ∑ s, ∑ p, provisional D g i p s := by
  rw [Finset.sum_comm]
  simp_rw [F.row,target]
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,total_need H,
    ← F.remaining, Nat.cast_add,add_sub_cancel_right, bit_total]
  rfl

lemma outside (hs : s ∉ X.passive i) :
    target X g i s = ∑ p, provisional D g i p s := by
  rw [target,need,if_neg hs,F.none_claim hs,Set.ncard_empty,Nat.cast_zero,sub_self]
  exact (Finset.sum_eq_zero fun p _ ↦ zero_provisional D (fun h ↦ hs h.2.1)).symm

lemma offered (i : ι) (s : Block L h) :
    ∑ p ∈ (remainder B Z i).toFinset, offer D i s p (g p) =
      ((claim g i s).ncard:ℝ) + ∑ p, provisional D g i p s := by
  unfold offer
  rw [Finset.sum_add_distrib,bit_sum]
  have he : {p ∈ remainder B Z i | g p i = some s} = claim g i s := by
    ext p
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨(F.took h).1,h⟩⟩
  rw [he]
  congr 1
  calc
    _ = ∑ p ∈ (remainder B Z i).toFinset, provisional D g i p s := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hh := mem_toFinset.mp hp
      by_cases hn : g p i = none <;> simp [provisional,free,hh,hn]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      exact zero_provisional D fun h ↦ hp (mem_toFinset.mpr h.1.1)

lemma bridge_size (hs : s ∈ X.passive i) {t : Block L h} (ht : t ∈ X.passive i) :
    floorMass n L ≤ ((bridge (provisional D g i) s t).ncard:ℝ) := by
  refine (F.available i s t).trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_))
  rintro p ⟨⟨hp,hps,hpt⟩,hn⟩
  exact ⟨pos_provisional D ⟨⟨hp,hn⟩,hs,hps⟩,pos_provisional D ⟨⟨hp,hn⟩,ht,hpt⟩⟩

lemma correct_row (H : Special X Y Z) (i : ι) : ∃ w, Corrected X Y Z g i w := by
  have hm : ∑ s ∈ (X.passive i).toFinset, target X g i s =
      ∑ s ∈ (X.passive i).toFinset, ∑ p, provisional D g i p s := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_subset (Finset.subset_univ (X.passive i).toFinset)
        (fun s _ hs ↦ sub_eq_zero.mpr (F.outside (fun h ↦ hs (mem_toFinset.mpr h)))),
      Finset.sum_sub_distrib, F.margins H, sub_self]
  have hb (s : Block L h) (hs : s ∈ X.passive i) :
      |target X g i s - ∑ p, provisional D g i p s| ≤ epsilon k L * floorMass n L := by
    have h := F.close i s hs
    rw [F.offered] at h
    rw [target,need,if_pos hs,sub_sub]
    exact h
  have hl := X.par.rLp
  have hn := X.par.rnp
  obtain ⟨w,hr,hc,hd,hz⟩ := correct (provisional D g i) (X.passive i) (target X g i)
    (by exact_mod_cast X.passive_positive i) hm (fun _ ↦ F.outside)
    (epsilon k L) (floorMass n L) (by unfold epsilon; positivity)
    (by unfold floorMass; positivity) hb (fun _ hs _ ht ↦ F.bridge_size hs ht)
  refine ⟨w,fun p ↦ (hr p).trans (F.row i p),hc,?_,?_⟩
  · intro p s h
    have he := zero_provisional D h
    exact (hz p s he.le).trans he
  intro p s h
  exact Bounds.lift X.par (range_provisional D h) (hd p s)

end First


namespace Corrected
variable {w : β → Block L h → ℝ} (C : Corrected X Y Z g i w)
include C

lemma nonneg (p : β) (s : Block L h) : 0 ≤ w p s := by
  by_cases h : cell X Y Z g i p s
  · exact le_trans (by positivity) (C.range p s h).1
  exact (C.zero p s h).ge

lemma allowed {p : β} {s : Block L h} (hp : 0 < w p s) : cell X Y Z g i p s := by
  by_contra h
  exact hp.ne' (C.zero p s h)

lemma upper (p : β) (s : Block L h) :
    w p s ≤ bit (p ∈ free B Z g i) * (200*L/k) := by
  by_cases h : cell X Y Z g i p s
  · rw [bit_of_true h.1,one_mul]
    exact (C.range p s h).2
  rw [C.zero p s h]
  exact mul_nonneg (bit_nonneg _) (by positivity)

lemma fit (s : Block L h) : (claim g i s).ncard ≤ need X i s := by
  have hh : (0:ℝ) ≤ target X g i s :=
    (Finset.sum_nonneg fun p _ ↦ C.nonneg p s).trans_eq (C.col s)
  exact Nat.cast_le.mp (sub_nonneg.mp hh)

lemma exact_cap (s : Block L h) : ∑ p, w p s = (cap X g i s:ℝ) := by
  rw [C.col,cap,Nat.cast_sub (C.fit s)]
  rfl

lemma fill (hs : s ∈ X.passive i) :
    (claim g i s).ncard + cap X g i s = X.size s := by
  rw [cap,Nat.add_sub_of_le (C.fit s),need,if_pos hs]

lemma room (F : First D g) (hs : s ∈ X.passive i) :
    X.size s ≤ L^20 * cap X g i s := by
  let U := {p ∈ joint X Y Z i s s | g p i = none}
  have hu (p : β) (hp : p ∈ U) : 1/(20*(k:ℝ)) ≤ w p s :=
    (C.range p s ⟨⟨hp.1.1,hp.2⟩,hs,hp.1.2.1⟩).1
  apply Bounds.room X.par (X.groups.width s).2
  calc
    _ ≤ (U.ncard:ℝ) * (1/(20*(k:ℝ))) :=
      mul_le_mul_of_nonneg_right (F.available i s s) (by positivity)
    _ = ∑ _ ∈ U.toFinset, 1/(20*(k:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
    _ ≤ ∑ p ∈ U.toFinset, w p s :=
      Finset.sum_le_sum fun p hp ↦ hu p (mem_toFinset.mp hp)
    _ ≤ ∑ p, w p s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ ↦ C.nonneg p s)
    _ = _ := C.exact_cap s

end Corrected
end Rota.Full.Pass
