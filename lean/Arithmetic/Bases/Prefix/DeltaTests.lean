import Arithmetic.Bases.Prefix.DeltaOrder
import Mathlib.Tactic.NormNum

/-! Concrete cyclic positions for the separated and avoiding tests. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B A D : Set α} {n : ℕ}
  {a b c d e w : α} {f : α → α} {t : ZMod n → α}

lemma separated_of_blocks (hd : Disjoint A D)
    (ha : t 0 ∈ A) (hb : t 1 ∈ A) (hd' : t 3 ∈ D) (he : t 4 ∈ D) :
    Disjoint ({0,0+1} : Set (ZMod n)) {3,3+1} := by
  have eq₄ : (3 : ZMod n) + 1 = 4 := by norm_num
  rw [zero_add,eq₄]
  apply disjoint_left.mpr
  intro i hi hj
  have h₁ : t i ∈ A := by
    rcases mem_insert_iff.mp hi with h | h
    · rwa [h]
    · rwa [mem_singleton_iff.mp h]
  have h₂ : t i ∈ D := by
    rcases mem_insert_iff.mp hj with h | h
    · rwa [h]
    · rwa [mem_singleton_iff.mp h]
  exact disjoint_left.mp hd h₁ h₂

lemma Tests.of_six (hd : Disjoint A D)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd' : d ∈ D) (he : e ∈ D) (hw : w ∈ D)
    (h₀ : t 0 = a) (h₁ : t 1 = b) (h₂ : t 2 = c)
    (h₃ : t 3 = d) (h₄ : t 4 = e) (h₅ : t 5 = w)
    (h : R.Good B f a b c) (h' : R.Good B f d e w) :
    Tests R B t f := by
  have eq₄ : (3 : ZMod n) + 1 = 4 := by norm_num
  have eq₅ : (3 : ZMod n) + 2 = 5 := by norm_num
  have ht : R.Good B f (t 0) (t (0+1)) (t (0+2)) := by rwa [zero_add,zero_add,h₀,h₁,h₂]
  have ht' : R.Good B f (t 3) (t (3+1)) (t (3+2)) := by rwa [eq₄,eq₅,h₃,h₄,h₅]
  refine ⟨⟨0,3,ht,ht',separated_of_blocks (t := t) hd
    (h₀.symm ▸ ha) (h₁.symm ▸ hb) (h₃.symm ▸ hd') (h₄.symm ▸ he)⟩,?_⟩
  intro i _
  have hA : window t 0 ⊆ A := by
    rw [window,zero_add,zero_add,h₀,h₁,h₂]
    exact insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc⟩⟩
  have hD : window t 3 ⊆ D := by
    rw [window,eq₄,eq₅,h₃,h₄,h₅]
    exact insert_subset_iff.mpr ⟨hd',pair_subset_iff.mpr ⟨he,hw⟩⟩
  by_cases hi : i ∈ A
  · exact ⟨3,ht',fun h ↦ disjoint_left.mp hd hi (hD h)⟩
  exact ⟨0,ht,fun h ↦ hi (hA h)⟩

lemma Tests.of_five (hn : n = 5) (hd : Disjoint A D)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd' : d ∈ D) (he : e ∈ D) (hab : a ≠ b) (hac : a ≠ c)
    (h₀ : t 0 = a) (h₁ : t 1 = b) (h₂ : t 2 = c)
    (h₃ : t 3 = d) (h₄ : t 4 = e)
    (h : R.Good B f a b c) (h' : R.Good B f b c d)
    (h'' : R.Good B f d e a) : Tests R B t f := by
  subst n
  have eq₂ : (1 : ZMod 5) + 1 = 2 := by decide
  have eq₃ : (1 : ZMod 5) + 2 = 3 := by decide
  have eq₄ : (3 : ZMod 5) + 1 = 4 := by decide
  have eq₅ : (3 : ZMod 5) + 2 = 0 := by decide
  have ht : R.Good B f (t 0) (t (0+1)) (t (0+2)) := by rwa [zero_add,zero_add,h₀,h₁,h₂]
  have ht' : R.Good B f (t 1) (t (1+1)) (t (1+2)) := by rwa [eq₂,eq₃,h₁,h₂,h₃]
  have ht'' : R.Good B f (t 3) (t (3+1)) (t (3+2)) := by rwa [eq₄,eq₅,h₃,h₄,h₀]
  refine ⟨⟨0,3,ht,ht'',separated_of_blocks (t := t) hd
    (h₀.symm ▸ ha) (h₁.symm ▸ hb) (h₃.symm ▸ hd') (h₄.symm ▸ he)⟩,?_⟩
  intro i _
  have hA : window t 0 ⊆ A := by
    rw [window,zero_add,zero_add,h₀,h₁,h₂]
    exact insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc⟩⟩
  by_cases hi : i ∈ A
  · have hid : i ≠ d := fun hh ↦ disjoint_left.mp hd hi (hh ▸ hd')
    have hie : i ≠ e := fun hh ↦ disjoint_left.mp hd hi (hh ▸ he)
    by_cases hia : i = a
    · subst i
      exact ⟨1,ht',by simp [window,eq₂,eq₃,h₁,h₂,h₃,hab,hac,hid]⟩
    exact ⟨3,ht'',by simp [window,eq₄,eq₅,h₃,h₄,h₀,hid,hie,hia]⟩
  exact ⟨0,ht,fun h ↦ hi (hA h)⟩

end Rota.Delta
