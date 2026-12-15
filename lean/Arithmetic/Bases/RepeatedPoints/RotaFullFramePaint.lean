import Arithmetic.Bases.RepeatedPoints.RotaFullFrameTags

/-! Erasing the tags, retaining all information required for the repair. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

abbrev Layout := ι → Fin D.b → β

def slots (X : D.Layout) (c : Fin D.b) : Set ι := {i | X i c ∈ D.Q i}

def plain (X : D.Layout) (c : Fin D.b) : Set β := col X c '' (D.slots X c)ᶜ

structure Painted (X : D.Layout) : Prop where
  rows : Arranged D.T X
  clean : ∀ c, InjOn (col X c) (D.slots X c)ᶜ
  few : ∀ c, (D.slots X c).ncard ≤ 2*D.h
  load : ∀ i c, (D.L i ∩ D.plain X c).ncard ≤ 2*(D.t i / 1000)

variable {D} {X : D.Layout}

lemma cell (h : Arranged D.T X) (i : ι) (c : Fin D.b) : X i c ∈ D.T i :=
  (h i).2.subset (mem_range_self _)

lemma slots_sub (X : D.Layout) (c : Fin D.b) : D.slots X c ⊆ D.J :=
  fun _ hm ↦ (mem_Q hm).1

lemma slots_sum (h : Arranged D.T X) :
    ∑ c, (D.slots X c).ncard ≤ D.b * D.r := by
  have hh (c : Fin D.b) : (D.slots X c).ncard = ∑ i, flag (D.Q i) (X i c) := by
    rw [slots,ncard_eq_toFinset_card',toFinset_setOf]
    simp only [flag,Finset.sum_boole,Nat.cast_id]
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) D.Q_sum
  rw [flag_image _ (h i).1,(h i).2,inter_eq_self_of_subset_left (D.Q_subset i)]

variable (D)

/-- Initial positions need not agree with the prescribed positions. -/
theorem paint : ∃ X : D.Layout, D.Painted X := by
  obtain ⟨Z,hZ,hp⟩ := D.tagged_balance
  let X : D.Layout := fun i c ↦ (Z i c).1
  have hx (i : ι) (c : Fin D.b) : X i c ∈ D.T i ∧ D.tag i (X i c) = Z i c := by
    obtain ⟨p,h₁,h₂⟩ := (hZ.rows i).2.subset (mem_range_self c)
    have he : X i c = p := (congrArg Prod.fst h₂).symm
    rw [he]
    exact ⟨h₁,h₂⟩
  have hh {i : ι} {c : Fin D.b} (hi : i ∉ D.slots X c) : Z i c = (X i c,false) := by
    change X i c ∉ D.Q i at hi
    exact (hx i c).2.symm.trans (by simp [tag,hi])
  refine ⟨X,?_,?_,?_,?_⟩
  · intro i
    have hi : Injective (X i) := by
      intro c d he
      apply (hZ.rows i).1
      rw [← (hx i c).2,← (hx i d).2,he]
    refine ⟨hi,eq_of_subset_of_ncard_le (by rintro _ ⟨c,rfl⟩; exact (hx i c).1) ?_⟩
    rw [D.ok.sizes,ncard_range_of_injective hi,Nat.card_fin]
  · intro c i hi j hj he
    apply hZ.cols c
    change X i c = X j c at he
    unfold col
    rw [hh hi,hh hj,he]
  · intro c
    refine le_trans ?_ (hp none c).le
    refine ncard_le_ncard_of_injOn (col Z c) ?_ (hZ.cols c).injOn
    intro i hi
    exact ⟨by
      change (Z i c).2 = true
      rw [← (hx i c).2]
      exact decide_eq_true hi,mem_range_self _⟩
  intro i c
  refine le_trans ?_ (hp (some i) c).le
  refine ncard_le_ncard_of_injOn (fun p ↦ (p,false)) ?_
    (fun _ _ _ _ he ↦ congrArg Prod.fst he)
  rintro _ ⟨hp',k,hk,rfl⟩
  exact ⟨⟨_,hp',rfl⟩,⟨k,hh hk⟩⟩

end Rota.Full.Freeze.Board
