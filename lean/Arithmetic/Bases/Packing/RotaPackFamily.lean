import Arithmetic.Bases.Binary.RotaBinaryPartition

/-! Disjoint bases for several prescribed contractions. The unused part
is a single extra colour of fixed capacity. -/
noncomputable section
namespace Rota.Binary.Rank
open Finset
open scoped Classical

variable {β ι : Type*} [DecidableEq β] [Fintype ι]

def surplus (β : Type*) [DecidableEq β] (d : ℕ) : Rank β where
  val J := if J = ∅ then 0 else d
  empty := by simp
  mono := by
    intro A B h
    by_cases hB : B = ∅
    · subst B
      simp [show A = ∅ by simpa using h]
    simp only [if_neg hB]
    split <;> omega
  sub A B := by
    by_cases ha : A = ∅
    · simp [ha]
    by_cases hb : B = ∅
    · simp [hb]
    rw [if_neg ha,if_neg hb]
    split <;> split <;> omega

theorem pack_family (I : Finset β) (R : ι → Rank β)
    (h : ∀ J ⊆ I, J.card + ∑ i, R i I ≤ I.card + ∑ i, R i J) :
    ∃ P : ι → Finset β,
      (∀ i, P i ⊆ I) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, (R i).Indep (P i) ∧ (P i).card = R i I ∧ R i (P i) = R i I := by
  classical
  let d := I.card - ∑ i, R i I
  let Q : Option ι → Rank β := fun b => b.elim (surplus β d) R
  have hc : Capacity Q I := by
    intro J hJ
    by_cases he : J = ∅
    · subst J; simp
    rw [Fintype.sum_option]
    change J.card ≤ (if J = ∅ then 0 else d) + ∑ i, R i J
    rw [if_neg he]
    have hh := h J hJ
    unfold d
    omega
  obtain ⟨f,hf⟩ := partition hc
  let C := cell I f
  have hu (b : Option ι) : C b ⊆ I := filter_subset _ _
  have hle (b : Option ι) (_ : b ∈ univ) : (C b).card ≤ Q b I :=
    (hf b).le.trans ((Q b).mono (hu b))
  have ht : ∑ b, (C b).card = I.card := by
    simp only [C,cell,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]
  have hh := h ∅ (empty_subset _)
  simp only [card_empty,zero_add,val_empty,sum_const_zero,add_zero] at hh
  have eq : ∑ b, (C b).card = ∑ b, Q b I := by
    rw [ht,Fintype.sum_option]
    change I.card = (if I = ∅ then 0 else d) + ∑ i, R i I
    by_cases hi : I = ∅
    · simp [hi]
    rw [if_neg hi]
    exact (Nat.sub_add_cancel hh).symm
  refine ⟨fun i => C (some i), fun i => hu _,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro b h₁ h₂
    exact hij (Option.some.inj ((mem_cell.mp h₁).2.symm.trans (mem_cell.mp h₂).2))
  intro i
  have he : (C (some i)).card = R i I :=
    (sum_eq_sum_iff_of_le hle).mp eq _ (mem_univ _)
  have h₁ : (C (some i)).card ≤ R i (C (some i)) := (hf (some i)).le
  exact ⟨hf (some i),he,le_antisymm ((R i).mono (hu _)) (he.ge.trans h₁)⟩

end Rota.Binary.Rank
