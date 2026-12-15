import Arithmetic.Bases.Prefix.DeltaAssemble

/-! Arbitrary square row and column indices, including the rank-two case. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι β κ : Type*} {h δ : ℕ} {F : ℕ → Set α}
  {s t : ι} {B : ι → Set α} {R : Rank α}

lemma range_equiv (e : ι ≃ β) (f : β → α) : range (fun i ↦ f (e i)) = range f := by
  rw [range_comp',e.range_eq_univ,image_univ]

namespace Rank

variable [Finite ι]

/-- The ordinary square formulation with row sets that may overlap. -/
def Arranged (R : Rank α) (B : ι → Set α) : Prop :=
  ∃ A : ι → ι → α, (∀ i, range (A i) = B i) ∧ ∀ j, R.Base (range fun i ↦ A i j)

lemma Split.arrange (hst : s ≠ t) (hn : Nat.card ι = R univ)
    (e : β ≃ ↑(({s,t} : Set ι)ᶜ)) (d : ι ≃ κ)
    (hs : R.Split (fun b ↦ B (e b).val) (B s) (B t) κ) : R.Arranged B := by
  classical
  obtain ⟨f,x,y,hf,hx,hy,hc⟩ := hs
  let A : ι → ι → α := fun i j ↦
    if hi : i ∈ ({s,t} : Set ι)ᶜ then f (d j) (e.symm ⟨i,hi⟩)
    else if i = s then x (d j) else y (d j)
  have hX (j : ι) : A s j = x (d j) := by simp [A]
  have hY (j : ι) : A t j = y (d j) := by simp [A,hst.symm]
  have hO (b : β) (j : ι) : A (e b).val j = f (d j) b := by
    have hh := (e b).property
    simp only [A,dif_pos hh,Subtype.coe_eta,Equiv.symm_apply_apply]
  refine ⟨A,?_,?_⟩
  · intro i
    by_cases hi : i ∈ ({s,t} : Set ι)ᶜ
    · obtain ⟨b,hb⟩ := e.surjective ⟨i,hi⟩
      have hh : (e b).val = i := congrArg Subtype.val hb
      rw [← hh,funext (hO b),range_equiv d (fun j ↦ f j b)]
      exact hf b
    have hi' : i = s ∨ i = t := by simpa only [mem_compl_iff,not_not,mem_insert_iff,mem_singleton_iff] using hi
    rcases hi' with rfl | rfl
    · rw [funext hX,range_equiv d x,hx]
    · rw [funext hY,range_equiv d y,hy]
  · intro j
    have hh : range (f (d j)) ∪ {x (d j),y (d j)} ⊆ range (fun i ↦ A i j) := by
      exact union_subset (range_subset_iff.mpr (fun b ↦ ⟨(e b).val,hO b j⟩))
        (pair_subset_iff.mpr ⟨⟨s,hX j⟩,⟨t,hY j⟩⟩)
    apply R.base_of_span ((R.max _).antisymm ((hc (d j)).ge.trans (R.mono hh)))
    rw [← Nat.card_coe_set_eq]
    exact (Finite.card_range_le _).trans hn.le

/-- Allow no ordinary rows when the rank is two. -/
lemma split_empty [Finite α] [IsEmpty β] {O : β → Set α}
    {X Y : Set α} (hn : R univ = 2) (hx : R.Base X) (hy : R.Base Y) :
    R.Split O X Y (Fin 2) := by
  obtain ⟨x,y,hx',hy',hh⟩ := (R.paired_of_bases hn hx hy).arrange _
  refine ⟨fun _ b ↦ isEmptyElim b,x,y,fun b ↦ isEmptyElim b,hx',hy',?_⟩
  intro i
  rw [range_eq_empty,empty_union,hh,hn]

/-- Arbitrary finite row indices and two distinguished exceptional rows. -/
theorem flag [Finite α] (fr : Frame R F h δ) (hn : Nat.card ι = R univ)
    (hst : s ≠ t) (hb : ∀ i, R.Base (B i))
    (ho : ∀ i, i ≠ s → i ≠ t → ∀ j ≤ h+1, (B i ∩ F j).ncard = 2*j) :
    R.Arranged B := by
  have hc : Nat.card ↑(({s,t} : Set ι)ᶜ) = 2*h+δ := by
    have hh := ncard_add_ncard_compl ({s,t} : Set ι)
    rw [ncard_pair hst,hn,fr.total] at hh
    rw [Nat.card_coe_set_eq]
    omega
  by_cases he : 2*h+δ = 0
  · have hr : R univ = 2 := by rw [fr.total]; omega
    have hem : ({s,t} : Set ι)ᶜ = ∅ := by
      apply (ncard_eq_zero).mp
      rw [← Nat.card_coe_set_eq,hc,he]
    letI : IsEmpty ↑(({s,t} : Set ι)ᶜ) := ⟨fun i ↦ hem.subset i.property⟩
    obtain ⟨d⟩ : Nonempty (ι ≃ Fin 2) := Finite.card_eq.mp (by rw [hn,hr,Nat.card_fin])
    exact Split.arrange hst hn (Equiv.refl _) d (split_empty hr (hb s) (hb t))
  letI : NeZero (2*h+δ) := ⟨he⟩
  obtain ⟨e⟩ : Nonempty (ZMod (2*h+δ) ≃ ↑(({s,t} : Set ι)ᶜ)) :=
    Finite.card_eq.mp (by rw [Nat.card_zmod,hc])
  obtain ⟨d⟩ : Nonempty (ι ≃ Columns h δ) :=
    Finite.card_eq.mp (by rw [hn,fr.total,columns_card])
  apply Split.arrange hst hn e d
  apply split_cyclic rfl fr _ (hb s) (hb t)
  intro i
  have hi : (e i).val ≠ s ∧ (e i).val ≠ t := 
    ⟨fun he ↦ (e i).property (Or.inl he),fun he ↦ (e i).property (Or.inr he)⟩
  exact ⟨hb _,ho _ hi.1 hi.2⟩

end Rank
end Rota.Delta
