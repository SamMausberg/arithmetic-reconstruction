import Arithmetic.Bases.Layers.DeltaLayer

/-! A Hall family with sufficiently few labels has a private omission. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def Narrow (d w : ℕ) : Prop := d ≤ 2 ∨ w ≤ d + 1 ∨ (d = 3 ∧ w ≤ 5)

lemma Narrow.mono {d v w : ℕ} (h : Narrow d w) (hv : v ≤ w) : Narrow d v := by
  unfold Narrow at *
  omega

lemma narrow_bound {d c w k : ℕ} (hn : Narrow d w) (hk : 2 ≤ k)
    (hc : c + k ≤ d) (hw : d ≤ w + 1) :
    k * (w + 1 - d) < (w - c) * 2 := by
  have he : w + 1 - d + d = w + 1 := by omega
  unfold Narrow at hn
  rcases hn with h|h|⟨h,h'⟩
  · rw [show k = 2 by omega]
    omega
  · have hn := Nat.mul_le_mul_left k (show w + 1 - d ≤ 2 by omega)
    by_cases h' : w ≤ d
    · have hh := Nat.mul_le_mul_left k (show w + 1 - d ≤ 1 by omega)
      by_cases h'' : w < d
      · rw [show w + 1 - d = 0 by omega,mul_zero]
        omega
      omega
    omega
  rcases (show k = 2 ∨ k = 3 by omega) with hk|hk <;> rw [hk] <;> omega

variable {α : Type*} {d : ℕ} {V : Fin d → Set α} {J : Set (Fin d)} {W : Set α}

lemma missing_count (hw : W.Finite) (hv : Normal V) (hs : ∀ i ∈ J, V i ⊆ W)
    [Fintype W] :
    {p : Fin d × W | p.1 ∈ J ∧ p.2.val ∉ V p.1}.ncard =
      J.ncard * (W.ncard + 1 - d) := by
  rw [count_prod,← count_ite]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp only [mem_setOf_eq,hi,true_and,if_true]
    have hb : BijOn (Subtype.val : W → α) {x | x.val ∉ V i} (W \ V i) :=
      ⟨fun x hx ↦ ⟨x.property,hx⟩,Subtype.val_injective.injOn,
        fun _ hx ↦ ⟨⟨_,hx.1⟩,hx.2,rfl⟩⟩
    rw [card hb]
    have := ncard_diff_add_ncard_of_subset (hs _ hi) hw
    have := (hv i).2
    omega
  simp [hi]

lemma private_label (hw : W.Finite) (hv : Normal V) (hg : Good V univ)
    (hs : ∀ i ∈ J, V i ⊆ W) (hn : Narrow d W.ncard) (hk : 2 ≤ J.ncard) :
    ∃ i ∈ J, ∃ x ∈ W, x ∉ V i ∧ ∀ j ∈ J, j ≠ i → x ∈ V j := by
  by_contra! hb
  letI : Fintype W := hw.fintype
  let H := {p : Fin d × W | p.1 ∈ J ∧ p.2.val ∉ V p.1}
  let S := {x : W | x.val ∉ core V J}
  have hlow (x : W) (hx : x ∈ S) : 2 ≤ {i | (i,x) ∈ H}.ncard := by
    change ¬ ∀ i ∈ J, x.val ∈ V i at hx
    push_neg at hx
    obtain ⟨i,hi,ho⟩ := hx
    obtain ⟨j,hj,hji,hj'⟩ := hb i hi x.val x.property ho
    have hp : {i,j} ⊆ {a | (a,x) ∈ H} :=
      insert_subset ⟨hi,ho⟩ (singleton_subset_iff.mpr ⟨hj,hj'⟩)
    simpa only [ncard_pair hji.symm] using ncard_le_ncard hp
  have hh : S.ncard * 2 ≤ H.ncard := by
    rw [count_prod']
    exact many hlow
  have he : BijOn (Subtype.val : W → α) S (W \ core V J) :=
    ⟨fun x hx ↦ ⟨x.property,hx⟩,Subtype.val_injective.injOn,
      fun _ hx ↦ ⟨⟨_,hx.1⟩,hx.2,rfl⟩⟩
  have hj := nonempty_of_ncard_ne_zero (show J.ncard ≠ 0 by omega)
  obtain ⟨i,hi⟩ := hj
  have hcore : core V J ⊆ W := (core_sub hi).trans (hs i hi)
  have h₁ := hg J (subset_univ _) ⟨i,hi⟩
  have h₂ := ncard_le_ncard (hs i hi) hw
  have hd : (W \ core V J).ncard = W.ncard - (core V J).ncard := by
    have := ncard_diff_add_ncard_of_subset hcore hw
    omega
  rw [card he,hd,show H.ncard = _ from missing_count hw hv hs] at hh
  exact (narrow_bound hn hk h₁ (by have := (hv i).2; omega)).not_ge hh

end Rota.Delta.Layer
