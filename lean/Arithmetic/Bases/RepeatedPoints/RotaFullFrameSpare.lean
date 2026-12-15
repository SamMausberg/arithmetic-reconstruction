import Arithmetic.Bases.RepeatedPoints.RotaFullFrameRepair

/-! A choice of a safe auxiliary column for every conflict. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

def saturated (u : Fin D.b → ℕ) : Set (Fin D.b) := {d | D.h ≤ u d}

def present (X : D.Layout) (x : β) : Set (Fin D.b) := {d | x ∈ strip X d}

structure Change (X : D.Layout) (u : Fin D.b → ℕ) (i : ι) (c d : Fin D.b) : Prop where
  free : i ∉ D.protectedRows X c
  copy : ∃ k, k ≠ i ∧ X k c = X i c
  room : u d < D.h
  spare : X i d ∈ D.L i
  unused : X i d ∉ strip X c
  absent : X i c ∉ strip X d

variable {D} {g : ι → β → Fin D.b} {X : D.Layout} {u : Fin D.b → ℕ} {c : Fin D.b} {i : ι}

lemma Repair.saturated_bound (h : D.Repair g X u) : (D.saturated u).ncard ≤ D.h := by
  apply Nat.le_of_mul_le_mul_left _ D.scale.budget_pos
  calc
    _ = ∑ _d ∈ (D.saturated u).toFinset, D.h := by
      rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',Nat.mul_comm]
    _ ≤ ∑ d ∈ (D.saturated u).toFinset, (D.deficit X d + u d) :=
      Finset.sum_le_sum fun _ hd ↦ le_trans (mem_toFinset (s := D.saturated u) |>.mp hd) (Nat.le_add_left _ _)
    _ ≤ ∑ d, (D.deficit X d + u d) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * D.b * D.r := h.total
    _ ≤ _ := D.scale.aggregate

lemma Repair.present_bound [Nonempty ι] (h : D.Repair g X u) (x : β) :
    (D.present X x).ncard ≤ freq D.T x := by
  have hh (d : Fin D.b) (hd : d ∈ D.present X x) : ∃ k, X k d = x := hd
  choose! f hf using hh
  refine ncard_le_ncard_of_injOn f ?_ ?_
  · intro d hd
    change x ∈ D.T (f d)
    rw [← hf d hd]
    exact cell h.rows _ _
  intro d hd e he ee
  apply (h.rows (f e)).1
  exact ((congrArg (fun k ↦ X k d) ee).symm.trans (hf d hd)).trans (hf e he).symm

lemma Repair.free_freq (h : D.Repair g X u) (hf : i ∉ D.protectedRows X c) :
    freq D.T (X i c) ≤ D.h ∨
      (10^6 * freq D.T (X i c) ≤ D.b ∧ D.b ≤ 2*D.t i) := by
  by_cases hi : i ∈ D.J
  · exact Or.inr ⟨light_swap hi (cell h.rows i c) (fun hm ↦ hf (Or.inl hm)),D.buffer_size hi⟩
  exact Or.inl (le_of_not_gt fun hm ↦ hf (Or.inr ⟨hi,hm⟩))

lemma Repair.spare (h : D.Repair g X u) (hf : i ∉ D.protectedRows X c) :
    ∃ d, u d < D.h ∧ X i d ∈ D.L i ∧ X i d ∉ strip X c ∧ X i c ∉ strip X d := by
  letI : Nonempty ι := ⟨i⟩
  let P := D.present X (X i c)
  let U := D.saturated u
  have hn : ¬ D.L i ⊆ ((D.L i ∩ strip X c) ∪ (X i '' P)) ∪ (X i '' U) := by
    have hc : D.hits X i c ≤ 2 * (D.t i / 1000) + 7 * D.h := by
      have := h.load i c
      have := h.cap c
      omega
    intro hs
    have h₁ := (ncard_le_ncard hs).trans (ncard_union_le _ _)
    have h₂ := (ncard_union_le (D.L i ∩ strip X c) (X i '' P)).trans
      (Nat.add_le_add hc ((ncard_image_le (Set.toFinite _)).trans (h.present_bound (X i c))))
    have h₃ : (X i '' U).ncard ≤ D.h :=
      (ncard_image_le (Set.toFinite _)).trans h.saturated_bound
    exact (D.scale.spare (D.t_min i) (h.free_freq hf)).not_ge
      (h₁.trans (Nat.add_le_add h₂ h₃))
  obtain ⟨x,hx,hne⟩ := Set.not_subset.mp hn
  obtain ⟨d,rfl⟩ := (h.rows i).2.symm.subset (D.L_subset i hx)
  exact ⟨d,lt_of_not_ge fun ht ↦ hne (Or.inr ⟨d,ht,rfl⟩),hx,
    fun he ↦ hne (Or.inl (Or.inl ⟨hx,he⟩)),fun he ↦ hne (Or.inl (Or.inr ⟨d,he,rfl⟩))⟩

lemma Repair.change (h : D.Repair g X u) (hc : ¬ Injective (col X c)) :
    ∃ i d, D.Change X u i c d := by
  have he : ∃ i, i ∉ D.protectedRows X c ∧ ∃ k, k ≠ i ∧ X k c = X i c := by
    by_contra! hn
    apply hc
    intro i k hh
    by_contra hne
    have hi : i ∈ D.protectedRows X c := by
      by_contra he
      exact hn i he k (Ne.symm hne) hh.symm
    have hk : k ∈ D.protectedRows X c := by
      by_contra he
      exact hn k he i hne hh
    exact hne (h.clean c hi hk hh)
  obtain ⟨i,hf,hk⟩ := he
  obtain ⟨d,hu,hs,he,ha⟩ := h.spare hf
  exact ⟨i,d,hf,hk,hu,hs,he,ha⟩

end Rota.Full.Freeze.Board
