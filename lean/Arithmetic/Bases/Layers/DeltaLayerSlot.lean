import Arithmetic.Bases.Layers.DeltaLayerGrow

/-! Route tokens among groups by cyclic permutations and omissions. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

structure Rotation {κ : Type*} (ι : Type*) (p : ι → Equiv.Perm κ) : Prop where
  derange : ∀ i a, p i a ≠ a
  unique : ∀ a b, b ≠ a → ∃! i, p i a = b

lemma rotate (ι κ : Type*) [Fintype ι] [Fintype κ]
    (h : Fintype.card ι + 1 = Fintype.card κ) :
    ∃ p : ι → Equiv.Perm κ, Rotation ι p := by
  let n := Fintype.card κ
  have hn : 0 < n := by unfold n; omega
  letI : NeZero n := ⟨hn.ne'⟩
  let e := Fintype.equivFin κ
  let D : Set (Fin n) := univ \ {0}
  have hd : Fintype.card ι = Fintype.card D := by
    rw [← Nat.card_eq_fintype_card (α:=D),Nat.card_coe_set_eq]
    unfold D
    rw [ncard_diff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_fin]
    unfold n; omega
  let f := Fintype.equivOfCardEq hd
  let p := fun i ↦ (e.trans (Equiv.addLeft (f i).val)).trans e.symm
  have he i a : e (p i a) = (f i).val + e a := e.apply_symm_apply _
  refine ⟨p,?_,?_⟩
  · intro i a hh
    have ht := he i a
    rw [hh] at ht
    exact (f i).property.2 (show (f i).val = 0 from
      add_right_cancel (ht.symm.trans (zero_add _).symm))
  intro a b hh
  let x : D := ⟨e b - e a,mem_univ _,fun he ↦ hh (e.injective (sub_eq_zero.mp he))⟩
  refine ⟨f.symm x,e.injective ?_,?_⟩
  · rw [he,f.apply_symm_apply]
    exact sub_add_cancel _ _
  intro i hi
  apply f.injective
  rw [f.apply_symm_apply]
  apply Subtype.ext
  have ht := he i a
  rw [hi] at ht
  exact (eq_sub_iff_add_eq.mpr ht.symm)

abbrev Slot {γ : Type*} (r : γ → ℕ) := Σ s, Fin (r s)

variable {α γ ι : Type*} {u : α → γ} {r : γ → ℕ} {s t : γ} {B : ι → Set α}

lemma slot_card [Fintype γ] (r : γ → ℕ) :
    Fintype.card (Slot r) = ∑ s, r s := by
  simp [Slot,Fintype.card_sigma]

lemma mk_inj {r : γ → ℕ} (s : γ) : Injective (Sigma.mk (β:=fun s ↦ Fin (r s)) s) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2

lemma group_card (r : γ → ℕ) (t : γ) : {a : Slot r | a.1 = t}.ncard = r t := by
  have h : BijOn (Sigma.mk t) univ {a : Slot r | a.1 = t} := by
    refine ⟨fun _ _ ↦ rfl,(mk_inj t).injOn,?_⟩
    rintro ⟨w,a⟩ ha
    change w = t at ha
    subst w
    exact ⟨a,mem_univ _,rfl⟩
  rw [← card h,ncard_univ,Nat.card_fin]

lemma except_card (r : γ → ℕ) (a : Slot r) (t : γ) :
    ({b : Slot r | b.1 = t} \ {a}).ncard = quota r a.1 t := by
  by_cases h : a.1 = t
  · rw [ncard_diff_singleton_of_mem (show a ∈ {b : Slot r | b.1 = t} from h),group_card]
    exact (if_pos h.symm).symm
  rw [diff_singleton_eq_self (show a ∉ {b : Slot r | b.1 = t} from h),group_card]
  exact (if_neg (Ne.symm h)).symm

structure Route (ι : Type*) {γ : Type*} (r : γ → ℕ) where
  p : ι → Equiv.Perm (Slot r)
  mark : γ → Slot r
  origin : ∀ s, (mark s).1 = s
  rot : Rotation ι p

namespace Route
variable (R : Route ι r)

def send (i : ι) (a : Slot r) := Equiv.swap a (R.mark a.1) (R.p i a)

lemma dest (i : ι) (a : Slot r) : (R.send i a).1 = (R.p i a).1 := by
  unfold send
  rw [Equiv.swap_apply_def,if_neg (R.rot.derange i a)]
  split
  · rename_i h
    rw [h,R.origin]
  rfl

lemma avoid (i : ι) (a : Slot r) : R.send i a ≠ R.mark a.1 := by
  intro h
  rw [send,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right] at h
  exact R.rot.derange i a h

lemma unique (a b : Slot r) (hb : b ≠ R.mark a.1) : ∃! i, R.send i a = b := by
  simp only [send,Equiv.swap_apply_eq_iff]
  exact R.rot.unique _ _ (fun h ↦ hb (by simpa using Equiv.swap_apply_eq_iff.mp h))

lemma onto (a : Slot r) : BijOn (fun i ↦ R.send i a) univ (univ \ {R.mark a.1}) := by
  refine ⟨fun i _ ↦ ⟨mem_univ _,R.avoid i a⟩,?_,?_⟩
  · exact fun _ _ _ _ h ↦ (R.unique a _ (R.avoid _ _)).unique h rfl
  intro b hb
  obtain ⟨i,hi,_⟩ := R.unique _ b hb.2
  exact ⟨i,mem_univ _,hi⟩

lemma count (a : Slot r) (t : γ) :
    {i | (R.p i a).1 = t}.ncard = quota r a.1 t := by
  have he : BijOn (fun i ↦ R.send i a) {i | (R.p i a).1 = t}
      ({b : Slot r | b.1 = t} \ {R.mark a.1}) := by
    refine ⟨fun i hi ↦ ⟨(R.dest i a).trans hi,R.avoid _ _⟩,
      (R.onto a).injOn.mono (subset_univ _),?_⟩
    intro b hb
    obtain ⟨i,_,hi⟩ := (R.onto a).surjOn ⟨mem_univ b,hb.2⟩
    exact ⟨i,(R.dest i a).symm.trans ((congrArg Sigma.fst hi).trans hb.1),hi⟩
  rw [card he,except_card,R.origin]

end Route
end Rota.Delta.Layer
