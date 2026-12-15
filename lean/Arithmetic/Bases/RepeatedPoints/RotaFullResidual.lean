import Arithmetic.Bases.RepeatedPoints.RotaFullDeliveryDef
import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
import Arithmetic.Bases.RepeatedPoints.RotaFullFlow

/-! Counts and weight estimates for passive labels. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h}

def live (B : ι → Set β) (Z : Action β ι L h) (p : β) : Set ι :=
  {i | p ∈ remainder B Z i}

omit [Fintype β] in
lemma live_count (B : ι → Set β) (Z : Action β ι L h) (p : β) :
    (live B Z p).ncard + (used B Z p).ncard = freq B p := by
  have hd : Disjoint (live B Z p) (used B Z p) :=
    Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h.2
  have he : live B Z p ∪ used B Z p = {i | p ∈ B i} := by
    ext i
    simp only [live,used,remainder,mem_union,mem_setOf_eq]
    tauto
  rw [← Set.ncard_union_eq hd,he]
  rfl

omit [Fintype ι] in
lemma row_count (B : ι → Set β) (Z : Action β ι L h) (i : ι) :
    (∑ s, (placed B Z i s).ncard) + (remainder B Z i).ncard = (B i).ncard := by
  simp only [placed,remainder,card_sum_prop]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have he (p : β) : (∑ s : Block L h, if Z i p = some s then 1 else 0 : ℕ) +
      (if Z i p = none then 1 else 0) = 1 := by
    cases hx : Z i p with
    | none => simp
    | some s => simp
  simp_rw [he]
  simp [Set.ncard_eq_toFinset_card']

namespace Config
variable (X)

lemma active_count : {i | X.free i ≠ ∅}.ncard ≤ L*m := by
  let V := Finset.univ.biUnion fun r ↦ (X.active r).toFinset
  have hsub : {i | X.free i ≠ ∅} ⊆ (V : Set ι) := by
    intro i hi
    have hh : ∃ r, i ∈ X.A r := by_contra fun h ↦ hi (X.no_free h)
    obtain ⟨r,hr⟩ := hh
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,mem_toFinset.mpr (X.flats.retained r hr)⟩
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset]
  have he (r : Fin L) : (X.active r).toFinset.card = m := by
    rw [← Set.ncard_eq_toFinset_card',X.groups.count]
  unfold V
  refine Finset.card_biUnion_le.trans ?_
  simp [he]

end Config

namespace Template
variable (Y)

lemma card_flex {p : β} (hp : X.smallPoint p) :
    {s | flexible X Y.S p s}.ncard = L * (Y.S p).ncard := by
  rw [card_sum_univ,sum_slots]
  have h : (∑ z : Slot h, if z ∈ Y.S p then 1 else 0 : ℕ) = (Y.S p).ncard := by
    rw [← card_sum_univ]
    rfl
  simp only [flexible,hp,true_and,slot_of,h,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]

lemma many_flex {p : β} (hp : X.smallPoint p) :
    k ≤ 8*L * {s | flexible X Y.S p s}.ncard := by
  rw [Y.card_flex hp]
  linarith only [Nat.mul_le_mul_left L (Y.many p),X.par.blocks]

lemma active_flex {p : β} (hp : X.smallPoint p) (i : ι) :
    {s ∈ X.free i | flexible X Y.S p s}.ncard ≤ (Y.S p).ncard := by
  by_cases ha : ∃ r, i ∈ X.A r
  · obtain ⟨r,hr⟩ := ha
    rw [card_sum_prop,X.sum_free hr]
    simp only [flexible,hp,true_and,slot_of]
    rw [← card_sum_univ (· ∈ Y.S p)]
    exact le_rfl
  simp [X.no_free ha]

lemma available_flex {p : β} (hp : X.smallPoint p) (i : ι) :
    k ≤ 16 * L * {s ∈ X.passive i | flexible X Y.S p s}.ncard := by
  let T := {s ∈ X.passive i | flexible X Y.S p s}
  have hsub : {s | flexible X Y.S p s} ⊆ T ∪
      insert (X.buffer i) {s ∈ X.free i | flexible X Y.S p s} := by
    intro s hs
    by_cases hb : s = X.buffer i
    · exact .inr (.inl hb)
    by_cases hf : s ∈ X.free i
    · exact .inr (.inr ⟨hf,hs⟩)
    exact .inl ⟨fun h ↦ h.elim hb hf,hs⟩
  have h1 := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  rw [Y.card_flex hp] at h1
  have h2 := (Set.ncard_insert_le (X.buffer i) {s ∈ X.free i | flexible X Y.S p s}).trans
    (Nat.add_le_add_right (Y.active_flex hp i) 1)
  have h3 : 1 ≤ (Y.S p).ncard := by
    by_contra! hn
    have h0 : (Y.S p).ncard = 0 := by omega
    have h := Y.many p
    rw [h0,mul_zero] at h
    have := X.par.hpos
    omega
  have h4 : L * (Y.S p).ncard ≤ 2*T.ncard := by
    have hl := Nat.mul_le_mul_right (Y.S p).ncard X.par.Llo
    omega
  have h5 := Y.many_flex hp
  rw [Y.card_flex hp] at h5
  exact h5.trans ((Nat.mul_le_mul_left _ h4).trans_eq (by ring))

lemma w_nonneg (i : ι) (p : β) (hp : p ∉ X.W) (s : Block L h) : 0 ≤ Y.w i p s := by
  by_cases hs : s ∈ X.passive i
  · exact (le_trans (by positivity) (Y.v_lower p hp s)).trans (Y.w_bound i p hp s hs).1
  rw [Y.w_zero i p s hs]

lemma w_global (i : ι) (p : β) (hp : p ∉ X.W) (s : Block L h) :
    Y.w i p s ≤ 2 * Y.v p s := by
  by_cases hs : s ∈ X.passive i
  · exact (Y.w_bound i p hp s hs).2
  rw [Y.w_zero i p s hs]
  have := Y.v_lower p hp s
  have : 0 ≤ Y.v p s := le_trans (by positivity) this
  positivity

end Template

namespace Special
variable (H : Special X Y Z)
include H

lemma rem_unmarked {i : ι} {p : β} (hp : p ∈ remainder B Z i) : p ∉ X.W := by
  intro hw
  have h1 := H.fixed i p (.inr ⟨hp.1,hw⟩)
  exact Option.noConfusion (hp.2.symm.trans h1)

lemma ultra_free {p : β} (hp : p ∈ ultra B n L) (hw : p ∉ X.W) :
    used B Z p = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  intro i hi
  have hn : Z i p ≠ none := hi.2
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hn
  rcases (H.allowed i p s hs).2.2 with hf|⟨_,hfix⟩
  · exact hf.1.1 hp
  rcases hfix with hD | hW
  · exact hw (X.flats.heavy_reserve i ⟨hD,X.ultra_heavy hp⟩)
  exact hw hW.2

lemma rem_card (i : ι) :
    (remainder B Z i).ncard = ∑ s ∈ (X.passive i).toFinset, X.size s := by
  have hc := row_count B Z i
  rw [X.input.sizes] at hc
  have h₁ := X.groups.total
  have he (s : Block L h) : (placed B Z i s).ncard +
      (if s ∈ X.passive i then X.size s else 0) = X.size s := by
    split
    · rename_i hs
      have hz : placed B Z i s = ∅ := Set.eq_empty_of_forall_notMem (fun p hp ↦
        (H.allowed i p s hp.2).2.1 hs)
      simp [hz]
    rename_i hs
    rw [H.count i s hs, add_zero]
  have h₂ := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ ↦ he s)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,h₁] at h₂
  have ht : Finset.univ.filter (· ∈ X.passive i) = (X.passive i).toFinset := by ext; simp
  rw [ht] at h₂
  omega

end Special

end Rota.Full
