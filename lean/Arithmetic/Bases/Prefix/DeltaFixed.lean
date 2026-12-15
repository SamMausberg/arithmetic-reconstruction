import Arithmetic.Bases.Prefix.DeltaPrescribed
import Arithmetic.Bases.Prefix.DeltaSolved

/-! A labelled version retaining every prescribed entry in the given rows. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite ι] {s t : ι} {B : Set α}
  {M : Matroid α} {c : α → ι} {A : ι → ι → α} {T : ι → Set α}

/-- A fixed arrangement of the ordinary rows can be retained if their
    column spans contain the complements of prescribed pairs in one common
    basis, every element of that basis being omitted twice. -/
theorem prescribed_layout (hr : M.eRank = ↑(Nat.card ι)) (hst : s ≠ t)
    (hB : M.IsBase B) (hb : ∀ i, M.IsBase {a | c a = i})
    (ha : ∀ i, i ≠ s → i ≠ t → BijOn (A i) univ {a | c a = i})
    (hs : ∀ j, T j ⊆ B) (hc : ∀ j, (T j).ncard + 2 = Nat.card ι)
    (hv : ∀ b ∈ B, {j | b ∉ T j}.ncard = 2)
    (hp : ∀ j, T j ⊆ M.closure ((fun i ↦ A i j) '' ({s,t} : Set ι)ᶜ)) :
    ∃ A' : ι → ι → α, Rota.Girth.Layout c A' ∧
      (∀ j, M.IsBase (range fun i ↦ A' i j)) ∧ ∀ i, i ≠ s → i ≠ t → A' i = A i := by
  classical
  have hn : 2 ≤ Nat.card ι := by have := hc s; omega
  obtain ⟨x,y,hx,hy,hcol⟩ := prescribed_gaps hn hr hB (hb s) (hb t) hs hc hv
  let A' (i : ι) := if i = s then x else if i = t then y else A i
  have hx' : A' s = x := by simp [A']
  have hy' : A' t = y := by simp [A',hst.symm]
  have he (i : ι) (hi : i ≠ s) (hi' : i ≠ t) : A' i = A i := by simp [A',hi,hi']
  refine ⟨A',layout_of_rows ?_,?_,he⟩
  · intro i
    by_cases hi : i = s
    · subst i; rw [hx']; exact hx
    by_cases hi' : i = t
    · subst i; rw [hy']; exact hy
    rw [he i hi hi']
    exact ha i hi hi'
  · intro j
    apply basis_of_closure hr (hcol j) (finite_range _)
    · rw [← Nat.card_coe_set_eq]
      exact Finite.card_range_le _
    have ht : (fun i ↦ A i j) '' ({s,t} : Set ι)ᶜ ⊆ range (fun i ↦ A' i j) := by
      rintro _ ⟨i,hi,rfl⟩
      have hs : i ≠ s := fun h ↦ hi (Or.inl h)
      have ht : i ≠ t := fun h ↦ hi (Or.inr h)
      exact ⟨i,by dsimp; rw [he i hs ht]⟩
    have hu : {x j,y j} ⊆ range (fun i ↦ A' i j) := pair_subset_iff.mpr
      ⟨⟨s,by dsimp; rw [hx']⟩,⟨t,by dsimp; rw [hy']⟩⟩
    exact union_subset ((hp j).trans (M.closure_mono ht))
      ((M.subset_closure _ (subset_union_right.trans (hcol j).subset_ground)).trans
        (M.closure_mono hu))

end Rota.Delta
