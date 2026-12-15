import Arithmetic.Bases.Prefix.DeltaOmitBlocks
import Arithmetic.Bases.Prefix.DeltaOmitPair

/-! Enlarge the independent family of columns by swapping two columns. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave
namespace Rota.Delta.Omit

variable {α : Type*} {n : ℕ} {V V' : Fin n → Set α}
    {I P Q J : Set (Fin n)} {j l k : Fin n} {S T F G : Set α} {x y : α}

lemma offending (hv : Normal V) (hv' : Normal V') (hi : Good V I)
    (hj : j ∈ J) (hs : J \ {j} ⊆ I)
    (hc : core V' J ⊆ core V (J \ {j})) (hb : n < (core V' J).ncard + J.ncard) :
    ∃ P, Block V I P ∧ J \ {j} ⊆ P ∧ core V P ⊆ V' j := by
  have hn : (J \ {j}).Nonempty := by
    by_contra h
    have he : J = {j} := Subset.antisymm
      (diff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)) (singleton_subset_iff.mpr hj)
    rw [he,core_singleton,ncard_singleton,(hv' j).2] at hb
    exact lt_irrefl _ hb
  have ht := ncard_le_ncard hc (hv.finite hn)
  have := hi _ hs hn
  have := ncard_diff_singleton_add_one hj
  obtain ⟨P,hp,hh⟩ := (show Tight V I (J \ {j}) from ⟨hs,hn,by omega⟩).extend
  have he := eq_of_subset_of_ncard_le hc (by omega) (hv.finite hn)
  exact ⟨P,hp,hh,(core_anti hh).trans (he.symm.subset.trans (core_sub hj))⟩

lemma blocked (hv : Normal V) (hi : Good V I) (h : ¬ Good V (insert j I)) :
    ∃ P, Block V I P ∧ core V P ⊆ V j := by
  unfold Good at h
  push_neg at h
  obtain ⟨J,hs,hn,hb⟩ := h
  have hj : j ∈ J := by
    by_contra h
    exact hb.not_ge (hi J (fun k hk ↦ (hs hk).resolve_left fun e ↦ h (e ▸ hk)) hn)
  have ht : J \ {j} ⊆ I := fun _ hk ↦ (hs hk.1).resolve_left hk.2
  obtain ⟨P,hp,_,hc⟩ := offending hv hv hi hj ht (core_anti diff_subset) hb
  exact ⟨P,hp,hc⟩

lemma off_bound (hv : Normal V) (hv' : Normal V') (hi : Good V I)
    (hj : j ∈ J) (hs : J \ {j} ⊆ I)
    (ho : ∀ k ∈ J, k ≠ j → V' k = V k)
    (hm : ∀ P, Block V I P → ¬ core V P ⊆ V' j) :
    (core V' J).ncard + J.ncard ≤ n := by
  by_contra! hb
  have hc : core V' J ⊆ core V (J \ {j}) :=
    fun _ h k hk ↦ by rw [← ho k hk.1 hk.2]; exact h _ hk.1
  obtain ⟨P,hp,_,ht⟩ := offending hv hv' hi hj hs hc hb
  exact hm P hp ht

lemma augment (hv : Normal V) (hv' : Normal V') (hi : Good V I)
    (hp : Block V I P) (hq : Block V I Q) (hl : l ∉ P) (hjl : l ≠ j)
    (hs : core V P ⊆ V j)
    (hj' : (core V P \ V' j).ncard = 1) (hl' : (core V Q \ V' l).ncard = 1)
    (hc : V' j ∩ V' l ⊆ V j ∩ V l) (ho : ∀ k, k ≠ j → k ≠ l → V' k = V k) :
    Good V' (insert j I) := by
  intro J hJ hn
  have hd : J \ {j} ⊆ I := fun _ h ↦ (hJ h.1).resolve_left h.2
  by_cases hj : j ∈ J
  · by_cases hh : l ∈ J
    · have he : core V' J ⊆ core V J := by
        intro x hx k hk
        have ht := hc ⟨hx _ hj,hx _ hh⟩
        by_cases h₁ : k = j
        · subst k; exact ht.1
        by_cases h₂ : k = l
        · subst k; exact ht.2
        rw [← ho k h₁ h₂]
        exact hx k hk
      refine (Nat.add_le_add_right (ncard_le_ncard he (hv.finite hn)) _).trans ?_
      by_contra! hb
      obtain ⟨T,ht,hs',hsub⟩ := offending hv hv hi hj hd (core_anti diff_subset) hb
      have heq := hp.unique ht hv hi (hv j).1 (by have := (hv j).2; omega) hs hsub
      exact hl (heq.symm ▸ hs' ⟨hh,hjl⟩)
    exact off_bound hv hv' hi hj hd
      (fun k hk h ↦ ho k h (fun e ↦ hh (e ▸ hk)))
      (fun _ h ↦ hp.miss hv hi (hv' j).1 (hv' j).2 hj' h)
  have hs' : J ⊆ I := fun _ hk ↦ (hJ hk).resolve_left fun e ↦ hj (e ▸ hk)
  by_cases hh : l ∈ J
  · exact off_bound hv hv' hi hh (diff_subset.trans hs')
      (fun k hk h ↦ ho k (fun e ↦ hj (e ▸ hk)) h)
      (fun _ h ↦ hq.miss hv hi (hv' l).1 (hv' l).2 hl' h)
  have he : core V' J ⊆ core V J := by
    intro x h k hk
    rw [← ho k (fun e ↦ hj (e ▸ hk)) (fun e ↦ hh (e ▸ hk))]
    exact h _ hk
  exact (Nat.add_le_add_right (ncard_le_ncard he (hv.finite hn)) _).trans (hi _ hs' hn)


lemma other (hblocked : ∀ j ∉ I, ∃ P, Block V I P ∧ core V P ⊆ V j)
    (hall : ¬ ∃ x, ∀ j, x ∈ V j) (hj : j ∉ I) (hp : Block V I P) :
    ∃ l ∈ I, l ∉ P := by
  by_contra! h
  have hi : I ⊆ P := fun _ hi ↦ h _ hi
  have ht : P.ncard < n := by
    have he := ncard_le_ncard (show insert j P ⊆ univ from subset_univ _)
    rw [ncard_univ,Nat.card_fin,ncard_insert_of_notMem (fun h ↦ hj (hp.1.1 h))] at he
    omega
  obtain ⟨x,hx⟩ := nonempty_of_ncard_ne_zero (show (core V P).ncard ≠ 0 by
    have := hp.1.2.2; omega)
  refine hall ⟨x,?_⟩
  intro k
  by_cases hk : k ∈ I
  · exact hx k (hi hk)
  obtain ⟨Q,hq,hh⟩ := hblocked k hk
  exact hh (core_anti (hq.1.1.trans hi) hx)

variable {ι : Type*} [Fintype ι] {B : ι → Set α} {A : ι → Fin n → α}

lemma normal (hr : Fintype.card ι + 1 = n) (hA : Proper B A) : Normal (column A) := by
  intro j
  refine ⟨finite_range _,?_⟩
  rw [column,ncard_range_of_injective (hA.col j),Nat.card_eq_fintype_card,hr]

lemma no_common (hr : Fintype.card ι + 1 = n) (hA : Proper B A) :
    ¬ ∃ x, ∀ j, x ∈ column A j := by
  rintro ⟨x,hx⟩
  choose r h using fun j ↦ mem_range.mp (hx j)
  have hi : Injective r := by
    intro j k he
    have hh : A (r j) j = A (r k) k := (h j).trans (h k).symm
    rw [he] at hh
    exact hA.inj _ hh
  have := Fintype.card_le_of_injective r hi
  rw [Fintype.card_fin] at this
  omega

lemma grow (hr : Fintype.card ι + 1 = n) (hA : Proper B A)
    (hi : Good (column A) I) (hj : j ∉ I)
    (hmax : ∀ l ∉ I, ¬ Good (column A) (insert l I)) :
    ∃ A' : ι → Fin n → α, Proper B A' ∧ Good (column A') (insert j I) := by
  have hv := normal hr hA
  have hh := fun l hl ↦ blocked hv hi (hmax l hl)
  obtain ⟨P,hp,hs⟩ := hh j hj
  obtain ⟨l,hl,hp'⟩ := other hh (no_common hr hA) hj hp
  obtain ⟨Q,hq,hl'⟩ := hv.block hl
  have hn : P ≠ Q := fun e ↦ hp' (e.symm ▸ hl')
  have ht : core (column A) Q ⊆ column A l := core_sub hl'
  have hs' : ¬ core (column A) P ⊆ column A l := fun h ↦
    hn (hp.unique hq hv hi (hv l).1 (by have := (hv l).2; omega) h ht)
  have ht' : ¬ core (column A) Q ⊆ column A j := fun h ↦
    hn (hp.unique hq hv hi (hv j).1 (by have := (hv j).2; omega) hs h)
  obtain ⟨A',hA',h₁,h₂,h₃,h₄⟩ := pair hA hs ht hs' ht'
  exact ⟨A',hA',augment hv (normal hr hA') hi hp hq hp' (ne_of_mem_of_not_mem hl hj)
    hs h₁ h₂ h₃ h₄⟩

theorem improve (hr : Fintype.card ι + 1 = n) (hA : Proper B A) :
    ∃ A' : ι → Fin n → α, Proper B A' ∧ Good (column A') univ := by
  let U := {I : Set (Fin n) | ∃ A' : ι → Fin n → α, Proper B A' ∧ Good (column A') I}
  have h₀ : ∅ ∈ U := by
    refine ⟨A,hA,?_⟩
    rintro J hJ ⟨j,hj⟩
    exact (notMem_empty j (hJ hj)).elim
  obtain ⟨I,⟨A',hA',hi⟩,hm⟩ := (Set.toFinite U).exists_maximal ⟨∅,h₀⟩
  have hb (j : Fin n) (hj : j ∉ I) : ¬ ∃ A'' : ι → Fin n → α, Proper B A'' ∧
      Good (column A'') (insert j I) :=
    fun h ↦ hj ((show insert j I ⊆ I from hm h (subset_insert _ _)) (mem_insert _ _))
  have he : I = univ := eq_univ_of_forall fun j ↦ by_contra fun hj ↦
    hb j hj (grow hr hA' hi hj (fun l hl h ↦ hb l hl ⟨A',hA',h⟩))
  exact ⟨A',hA',he ▸ hi⟩

end Rota.Delta.Omit
