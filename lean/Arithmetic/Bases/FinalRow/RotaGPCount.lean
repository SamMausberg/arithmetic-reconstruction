import Arithmetic.Bases.FinalRow.RotaGPRank

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! A double count for edge coordinates of an alternating two-form. -/

section

variable {κ : Type*} [Fintype κ]

abbrev avoids (e : Idx × Idx) (i : Idx) : Prop := e.1 ≠ i ∧ e.2 ≠ i
abbrev omitAt (g : κ → Idx × Idx) (i : Idx) := {k // avoids (g k) i}

private lemma avoids_count (e : Idx × Idx) (he : e.1 ≠ e.2) :
    ∑ i, (if avoids e i then 1 else 0 : ℕ) = 3 := by
  exact (show ∀ j l : Idx, j ≠ l →
    ∑ i : Idx, (if j ≠ i ∧ l ≠ i then 1 else 0 : ℕ) = 3 by decide +kernel) e.1 e.2 he

private lemma count_omissions (g : κ → Idx × Idx) (hg : ∀ k, (g k).1 ≠ (g k).2)
    (hk : 5 ≤ Fintype.card κ) (hu : ∀ i, Fintype.card (omitAt g i) ≤ 3) :
    Fintype.card κ = 5 ∧ ∀ i, Fintype.card (omitAt g i) = 3 := by
  have he : ∑ i, Fintype.card (omitAt g i) = Fintype.card κ * 3 := by
    have step (i : Idx) : Fintype.card (omitAt g i) =
        ∑ k, (if avoids (g k) i then 1 else 0 : ℕ) := by
      rw [Finset.sum_boole, Fintype.card_subtype]
      rfl
    simp only [step]
    rw [Finset.sum_comm]
    simp [avoids_count _ (hg _)]
  have hle : ∑ i, Fintype.card (omitAt g i) ≤ ∑ _ : Idx, (3 : ℕ) :=
    Finset.sum_le_sum fun i _ ↦ hu i
  have ht : ∑ _ : Idx, (3 : ℕ) = 15 := by simp [Idx]
  have hn : Fintype.card κ = 5 := by omega
  exact ⟨hn,fun i ↦ (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
    (f:=fun j ↦ Fintype.card (omitAt g j)) (g:=fun _ ↦ 3)
    (fun j _ ↦ hu j)).1 (by omega) i (Finset.mem_univ _)⟩

variable {M : Type*} [AddCommGroup M] [Module K M]

private lemma coeff_mem {x : κ → M} (hx : LinearIndependent K x)
    {c : κ → K} {k : κ} (hc : c k ≠ 0) {P : Submodule K M}
    (hP : (∑ l, c l • x l) ∈ P) (hs : P ≤ span K (x '' {k}ᶜ)) : False := by
  apply hx.notMem_span k
  rw [← (span K (x '' {k}ᶜ)).smul_mem_iff hc]
  have hh := hs hP
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hh
  have ht : (∑ l ∈ Finset.univ.erase k, c l • x l) ∈ span K (x '' {k}ᶜ) := by
    apply Submodule.sum_mem
    intro l hl
    exact Submodule.smul_mem _ _ (subset_span ⟨l,(Finset.mem_erase.1 hl).1,rfl⟩)
  exact (Submodule.add_mem_iff_left _ ht).1 hh

variable [FiniteDimensional K M]

lemma omission_basis (g : κ → Idx × Idx) {x : κ → M} (hx : LinearIndependent K x)
    (hg : ∀ k, (g k).1 ≠ (g k).2)
    (hk : 5 ≤ Fintype.card κ) (P : Idx → Submodule K M)
    (hP : ∀ i, finrank K (P i) ≤ 3) (hm : ∀ i k, avoids (g k) i → x k ∈ P i) :
    Fintype.card κ = 5 ∧ ∀ i, Fintype.card (omitAt g i) = 3 ∧
      ∀ k, ¬ avoids (g k) i → P i ≤ span K (x '' {k}ᶜ) := by
  have hle (i : Idx) :
      span K (range (fun k : omitAt g i ↦ x k.1)) ≤ P i := by
    apply span_le.2
    rintro _ ⟨k,rfl⟩
    exact hm _ _ k.2
  have he (i : Idx) : finrank K (span K (range (fun k : omitAt g i ↦ x k.1))) =
      Fintype.card (omitAt g i) := finrank_span_eq_card
    (hx.comp (fun k : omitAt g i ↦ k.1) Subtype.val_injective)
  obtain ⟨hk',ht⟩ := count_omissions g hg hk (fun i ↦
    (he i).symm.le.trans ((Submodule.finrank_mono (hle i)).trans (hP i)))
  refine ⟨hk', fun i ↦ ⟨ht i, fun k hki ↦ ?_⟩⟩
  have heq := Submodule.eq_of_le_of_finrank_le (hle i)
    ((hP i).trans (by rw [he,ht]))
  rw [← heq]
  apply span_le.2
  rintro _ ⟨j,rfl⟩
  exact subset_span ⟨j.1, fun h ↦ hki ((show j.1 = k from h) ▸ j.2),rfl⟩

end

lemma support_bound {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (Q : Idx × Idx → M) (hdiag : ∀ i, Q (i,i) = 0)
    (hQ : 5 ≤ finrank K (span K (range Q))) (P : Idx → Submodule K M)
    (hP : ∀ i, finrank K (P i) ≤ 3)
    (hm : ∀ i e, avoids e i → Q e ∈ P i) (i : Idx) :
    (Finset.univ.filter (fun j ↦ Q (i,j) ≠ 0)).card ≤ 2 := by
  obtain ⟨κ,g,hinj,hsp,hl⟩ := exists_linearIndependent' K Q
  letI : Fintype κ := Fintype.ofInjective _ hinj
  let x : κ → M := Q ∘ g
  have hg (k : κ) : (g k).1 ≠ (g k).2 := by
    intro he
    apply hl.ne_zero k
    change Q (g k) = 0
    rw [show g k = ((g k).1,(g k).1) from Prod.ext rfl he.symm, hdiag]
  have hk : 5 ≤ Fintype.card κ := by rwa [← finrank_span_eq_card hl,hsp]
  obtain ⟨hc,hc'⟩ := omission_basis g hl hg hk P hP (fun a k ↦ hm a (g k))
  let I := {k // ¬ avoids (g k) i}
  let other (k : I) := if (g k.1).1 = i then (g k.1).2 else (g k.1).1
  have hI : Fintype.card I = 2 := by
    unfold I
    rw [Fintype.card_subtype_compl, hc]
    change 5 - Fintype.card (omitAt g i) = 2
    rw [(hc' i).1]
  refine (Finset.card_le_card (t:=Finset.univ.image other) ?_).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ,hI]))
  intro j hj
  have hne := (Finset.mem_filter.1 hj).2
  have he : Q (i,j) ∈ span K (range x) := by
    unfold x
    rw [hsp]
    exact subset_span (mem_range_self _)
  obtain ⟨c,hcQ⟩ := (mem_span_range_iff_exists_fun K).1 he
  obtain ⟨k,hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra! hz
    apply hne
    rw [← hcQ]
    simp [hz]
  have hb (r : Idx) (hr : ¬ avoids (g k) r) : ¬ avoids (i,j) r := by
    intro h
    apply coeff_mem hl hk (P:=P r) _ ((hc' r).2 _ hr)
    rw [hcQ]
    exact hm _ _ h
  have ha : (g k).1 = i ∨ (g k).1 = j := by
    have h := hb (g k).1 (by simp [avoids])
    simp only [avoids] at h
    grind
  have hh : (g k).2 = i ∨ (g k).2 = j := by
    have h := hb (g k).2 (by simp [avoids])
    simp only [avoids] at h
    grind
  have h' := hg k
  have hn : ¬ avoids (g k) i := by unfold avoids; grind
  refine Finset.mem_image.2 ⟨⟨k,hn⟩,Finset.mem_univ _,?_⟩
  change (if (g k).1 = i then (g k).2 else (g k).1) = j
  grind

end Rota.Field5.GP
